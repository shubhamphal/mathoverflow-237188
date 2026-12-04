module

public import Mathlib.Computability.NFA
public import Mathlib.Computability.Partrec
public import Mathlib.Computability.RegularExpressions
public import Mathlib.SetTheory.Ordinal.Notation

@[expose] public section

namespace Mathoverflow237188

open List Nat Ordinal Set Function Sum RegularExpression Fintype

def encodeONote : ONote → ℕ
  | ONote.zero => 0
  | ONote.oadd e n a => Nat.pair (encodeONote e) (Nat.pair n.1 (encodeONote a)) + 1

theorem encodeONote_injective : Function.Injective encodeONote := by sorry

abbrev ExpPoly : Type := List (ℕ × ℕ)

abbrev OrdCNF : Type := List (ExpPoly × ℕ)

noncomputable def evalExpPoly : ExpPoly → Ordinal.{0}
  | [] => 0
  | (d, c) :: rest => ω ^ (d : Ordinal.{0}) * (c : Ordinal.{0}) + evalExpPoly rest

def expPolyNormal : ExpPoly → Prop
  | [] => True
  | (_, c) :: [] => 0 < c
  | (d₁, c₁) :: (d₂, c₂) :: rest =>
    0 < c₁ ∧ d₂ < d₁ ∧ expPolyNormal ((d₂, c₂) :: rest)

def expPolyLt : ExpPoly → ExpPoly → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | (d₁, c₁) :: r₁, (d₂, c₂) :: r₂ =>
    if d₁ < d₂ then true
    else if d₂ < d₁ then false
    else if c₁ < c₂ then true
    else if c₂ < c₁ then false
    else expPolyLt r₁ r₂

def expPolyInsert (d c : ℕ) : ExpPoly → ExpPoly
  | [] => if c = 0 then [] else [(d, c)]
  | (d', c') :: rest =>
    if c = 0 then (d', c') :: rest
    else if d' < d then (d, c) :: (d', c') :: rest
    else if d = d' then (d', c' + c) :: rest
    else (d', c') :: expPolyInsert d c rest

def expPolyNAdd (p q : ExpPoly) : ExpPoly := q.foldl (fun acc x => expPolyInsert x.1 x.2 acc) p

def expPolyGe (p : ExpPoly) (r : ℕ) : ExpPoly := p.filter (fun x => Nat.ble r x.1)

def expPolyToONote : ExpPoly → ONote
  | [] => 0
  | (d, c) :: rest =>
    if hc : 0 < c then
      ONote.oadd (ONote.ofNat d) ⟨c, hc⟩ (expPolyToONote rest)
    else
      expPolyToONote rest

noncomputable def evalOrdCNF : OrdCNF → Ordinal.{0}
  | [] => 0
  | (e, c) :: rest => ω ^ evalExpPoly e * (c : Ordinal.{0}) + evalOrdCNF rest

def ordCNFNormal : OrdCNF → Prop
  | [] => True
  | (e, c) :: rest =>
    expPolyNormal e ∧ 0 < c ∧ ordCNFNormal rest ∧ ∀ x ∈ rest, expPolyLt x.1 e = true

def ordCNFToONote : OrdCNF → ONote
  | [] => 0
  | (e, c) :: rest =>
    if hc : 0 < c then
      ONote.oadd (expPolyToONote e) ⟨c, hc⟩ (ordCNFToONote rest)
    else
      ordCNFToONote rest

theorem ordCNFToONote_repr_and_nf :
    ∀ {x : OrdCNF}, ordCNFNormal x →
      (ordCNFToONote x).repr = evalOrdCNF x ∧ (ordCNFToONote x).NF := by sorry

def encodeNatONote (d : ℕ) : ℕ :=
  if d = 0 then 0 else Nat.pair 0 (Nat.pair d 0) + 1

def encodeExpPoly : ExpPoly → ℕ
  | [] => 0
  | (d, c) :: rest =>
    if c = 0 then encodeExpPoly rest
    else Nat.pair (encodeNatONote d) (Nat.pair c (encodeExpPoly rest)) + 1

def encodeOrdCNF : OrdCNF → ℕ
  | [] => 0
  | (e, c) :: rest =>
    if c = 0 then encodeOrdCNF rest
    else Nat.pair (encodeExpPoly e) (Nat.pair c (encodeOrdCNF rest)) + 1

def ordPairRel : Ordinal.{0} × Ordinal.{0} → Ordinal.{0} × Ordinal.{0} → Prop :=
  Prod.Lex (· < ·) (· < ·)

theorem ordPairRel_wf : WellFounded ordPairRel := by sorry

noncomputable def ordNAddAux : Ordinal.{0} × Ordinal.{0} → Ordinal.{0} :=
  ordPairRel_wf.fix fun p rec =>
    max (⨆ a : { x : Ordinal.{0} // x < p.1 }, Order.succ (rec (a.1, p.2) (Prod.Lex.left _ _ a.2)))
      (⨆ b : { y : Ordinal.{0} // y < p.2 }, Order.succ (rec (p.1, b.1) (Prod.Lex.right _ b.2)))

noncomputable def ordNAdd (a b : Ordinal.{0}) : Ordinal.{0} := ordNAddAux (a, b)

theorem ordNAdd_comm (a b : Ordinal.{0}) : ordNAdd a b = ordNAdd b a := by sorry

theorem ordNAdd_assoc (a b c : Ordinal) : ordNAdd (ordNAdd a b) c = ordNAdd a (ordNAdd b c) := by
  sorry

def IsWQO {β : Type*} (r : β → β → Prop) : Prop :=
  ∀ f : ℕ → β, ∃ i j : ℕ, i < j ∧ r (f i) (f j)

theorem higman_sublist {α : Type*} [Finite α] : IsWQO ((· <+ ·) : List α → List α → Prop) := by
  sorry

theorem exists_wellOrder_extending_sublist {α : Type*} [Finite α] (L : Set (List α)) :
    ∃ (r : L → L → Prop) (_ : IsWellOrder L r),
      ∀ u v : L, u.1 <+ v.1 → u ≠ v → r u v := by sorry

def subwordTypeSet {α : Type} (L : Set (List α)) : Set Ordinal.{0} :=
  { o : Ordinal.{0} |
    ∃ (r : L → L → Prop) (hw : IsWellOrder L r), (∀ u v : L, u.1 <+ v.1 → u ≠ v → r u v) ∧
      o = @Ordinal.type L r hw }

noncomputable def subwordOrdinal {α : Type} (L : Set (List α)) : Ordinal.{0} :=
  sSup (subwordTypeSet L)

theorem subwordOrdinal_empty {α : Type} [Finite α] :
    subwordOrdinal (∅ : Set (List α)) = 0 := by sorry

theorem subwordOrdinal_singleton {α : Type} [Finite α] (w : List α) :
    subwordOrdinal ({w} : Set (List α)) = 1 := by sorry

theorem subwordOrdinal_mono {α : Type} [Finite α] {L₁ L₂ : Set (List α)} (h : L₁ ⊆ L₂) :
    subwordOrdinal L₁ ≤ subwordOrdinal L₂ := by sorry

def notAbove {α : Type*} (L : Set (List α)) (x : List α) : Set (List α) :=
  { y ∈ L | ¬ x <+ y }

theorem subwordOrdinal_union_le {α : Type} [Finite α] (L₁ L₂ : Set (List α)) :
    subwordOrdinal (L₁ ∪ L₂) ≤ ordNAdd (subwordOrdinal L₁) (subwordOrdinal L₂) := by sorry

theorem subwordOrdinal_attained {α : Type} [Finite α] (L : Set (List α)) :
    ∃ (r : L → L → Prop) (hw : IsWellOrder L r),
      (∀ u v : L, u.1 <+ v.1 → u ≠ v → r u v) ∧ @Ordinal.type L r hw = subwordOrdinal L := by sorry

theorem subwordOrdinal_eq_iSup_notAbove {α : Type} [Finite α] (L : Set (List α)) :
    subwordOrdinal L = ⨆ x : L, (subwordOrdinal (notAbove L x.1) + 1) := by sorry

def langAppend {α : Type*} (L₁ L₂ : Set (List α)) : Set (List α) :=
  { w | ∃ u ∈ L₁, ∃ v ∈ L₂, u ++ v = w }

theorem subwordOrdinal_langAppend_le_omega0_opow {α : Type} [Finite α]
    {L1 L2 : Set (List α)} {a b : Ordinal}
    (h1 : subwordOrdinal L1 ≤ ω ^ a) (h2 : subwordOrdinal L2 ≤ ω ^ b) :
    subwordOrdinal (langAppend L1 L2) ≤ ω ^ ordNAdd a b := by sorry

def downClosure {α : Type*} (L : Set (List α)) : Set (List α) :=
  { u | ∃ v ∈ L, u <+ v }

theorem subwordOrdinal_above_eq {α : Type} [Finite α] {L : Set (List α)} {e : Ordinal}
    (ho : subwordOrdinal L = ω ^ e) {w : List α} (hw : w ∈ downClosure L) :
    subwordOrdinal { v ∈ L | w <+ v } = ω ^ e := by sorry

def toFinLang (n : ℕ) (L : Set (List ℕ)) : Set (List (Fin n)) :=
  { u | u.map Fin.val ∈ L }

def BddAlpha (L : Set (List ℕ)) : Prop := ∃ n : ℕ, ∀ w ∈ L, ∀ a ∈ w, a < n

theorem subwordOrdinal_eq_toFinLang {n : ℕ} {L : Set (List ℕ)}
    (hL : ∀ w ∈ L, ∀ a ∈ w, a < n) :
    subwordOrdinal L = subwordOrdinal (toFinLang n L) := by sorry

abbrev TransList : Type := List (ℕ × ℕ × ℕ)

abbrev FinNFACode : Type := ℕ × ℕ × TransList × List ℕ × List ℕ

abbrev FinDFACode : Type := ℕ × ℕ × List ((ℕ × ℕ) × ℕ) × ℕ × List ℕ

inductive RunIn (trans : TransList) (C : List ℕ) : ℕ → List ℕ → ℕ → Prop
  | nil {p : ℕ} (hp : p ∈ C) : RunIn trans C p [] p
  | cons {p a s r : ℕ} {w : List ℕ} (hp : p ∈ C) (he : (p, a, s) ∈ trans)
      (hrest : RunIn trans C s w r) : RunIn trans C p (a :: w) r

def sccLang (trans : TransList) (C : List ℕ) (p r : ℕ) : Set (List ℕ) :=
  { w | RunIn trans C p w r }

def nfaLang : FinNFACode → Set (List ℕ)
  | (n, q, tr, init, acc) =>
    let t := tr.filter fun e => Nat.blt e.1 q && Nat.blt e.2.1 n && Nat.blt e.2.2 q
    { w | ∃ p ∈ init, ∃ r ∈ acc, RunIn t (List.range q) p w r }

def dropLetter (trans : TransList) (a : ℕ) : TransList := trans.filter fun e => !Nat.beq e.2.1 a

def maskTrans (trans : TransList) (mask : ℕ) : TransList := trans.filter fun e => mask.testBit e.2.1

def natMem (x : ℕ) (l : List ℕ) : Bool := l.any (fun y => Nat.beq y x)

def reachStep (trans : TransList) (C front : List ℕ) : List ℕ := C.filter fun v =>
    natMem v front ||
    trans.any (fun e => natMem e.1 front && natMem e.2.2 C && Nat.beq e.2.2 v)

def reachIn (fuel : ℕ) (trans : TransList) (C : List ℕ) (s : ℕ) : List ℕ :=
  Nat.rec (if natMem s C then [s] else []) (fun _ cur => reachStep trans C cur) fuel

def sccIn (fuel : ℕ) (trans : TransList) (C : List ℕ) (s : ℕ) : List ℕ :=
  C.filter fun u => natMem u (reachIn fuel trans C s) && natMem s (reachIn fuel trans C u)

def IsSCC (trans : TransList) (K : List ℕ) : Prop :=
  K.Nodup ∧ ∀ p ∈ K, ∀ r ∈ K, ∃ w, RunIn trans K p w r

def sccAlpha (n : ℕ) (trans : TransList) (K : List ℕ) : List ℕ := (List.range n).filter fun a =>
    trans.any (fun e => natMem e.1 K && natMem e.2.2 K && Nat.beq e.2.1 a)

def sccRankAux (n q : ℕ) : ℕ → TransList → List ℕ → ℕ
  | 0, _, _ => 0
  | d + 1, tr, K =>
    let sig := sccAlpha n tr K
    if sig.isEmpty then 0
    else
      1 + sig.foldl (fun best a => max best (K.foldl (fun b u =>
          max b (sccRankAux n q d (dropLetter tr a) (sccIn q (dropLetter tr a) K u))) 0)) 0

def sccRank (n q : ℕ) (trans : TransList) (K : List ℕ) : ℕ := sccRankAux n q n trans K

def sccRankTable (n q : ℕ) (trans : TransList) (C : List ℕ) : List (List ℕ) :=
  (List.range (2 ^ n)).foldl (fun tbl mask =>
    let tm := maskTrans trans mask
    let row := (List.range q).map fun v =>
      let K := sccIn q tm C v
      let sig := sccAlpha n tm K
      if sig.isEmpty then 0
      else
        1 + sig.foldl (fun best a =>
          let subRow := (tbl[mask - 2 ^ a]?).getD []
          max best (K.foldl (fun b u => max b ((subRow[u]?).getD 0)) 0)) 0
    tbl ++ [row]) []

theorem sccRank_unfold (n q : ℕ) (trans : TransList) (K : List ℕ) :
    sccRank n q trans K =
      if (sccAlpha n trans K).isEmpty then 0
      else 1 + (sccAlpha n trans K).foldl (fun best a => max best (K.foldl (fun b u =>
          max b (sccRank n q (dropLetter trans a) (sccIn q (dropLetter trans a) K u))) 0)) 0 := by
  sorry

theorem sccRank_eq_zero_iff {n q : ℕ} {trans : TransList} {K : List ℕ} :
    sccRank n q trans K = 0 ↔ sccAlpha n trans K = [] := by sorry

theorem sccRank_le_alpha_length (n q : ℕ) (trans : TransList) (K : List ℕ) :
    sccRank n q trans K ≤ (sccAlpha n trans K).length := by sorry

theorem sccRankTable_eq (n q : ℕ) (trans : TransList) (C : List ℕ) (hnd : C.Nodup)
    (hq : C.length ≤ q) (hCl : ∀ x ∈ C, x < q) :
    (sccRankTable n q trans C).length = 2 ^ n ∧
    ∀ mask < 2 ^ n, ∀ v < q, (((sccRankTable n q trans C)[mask]?).getD [])[v]?.getD 0 =
      sccRank n q (maskTrans trans mask) (sccIn q (maskTrans trans mask) C v) := by sorry

theorem exists_robust_scc_seq (n q : ℕ) :
    ∀ {r : ℕ}, 1 ≤ r → ∀ {trans : TransList} {K : List ℕ},
      IsSCC trans K → K.length ≤ q → (∀ e ∈ trans, e.2.1 < n) → sccRank n q trans K = r →
      ∀ {p p' : ℕ}, p ∈ K → p' ∈ K → ∀ (M : ℕ),
        ∃ f : (ω ^ (ω ^ ((r - 1 : ℕ) : Ordinal.{0}))).ToType → List ℕ,
          (∀ x, f x ∈ sccLang trans K p p') ∧
          (∀ x y, x < y → ∀ P S : List ℕ, P.length + S.length ≤ M → ¬ f y <+ P ++ f x ++ S) := by
  sorry

def langConcat {α : Type*} : List (Set (List α)) → Set (List α)
  | [] => {[]}
  | L :: Ls => langAppend L (langConcat Ls)

theorem subwordOrdinal_sccLang (n q : ℕ) : ∀ {r : ℕ}, 1 ≤ r → ∀ {trans : TransList} {K : List ℕ},
    IsSCC trans K → K.length ≤ q → (∀ e ∈ trans, e.2.1 < n) → sccRank n q trans K = r →
    ∀ {p p' : ℕ}, p ∈ K → p' ∈ K →
      subwordOrdinal (sccLang trans K p p') = ω ^ (ω ^ ((r - 1 : ℕ) : Ordinal)) := by sorry

def wordsOver (S : List ℕ) : Set (List ℕ) :=
  { w | ∀ a ∈ w, a ∈ S }

theorem subwordOrdinal_wordsOver {S : List ℕ} (hnd : S.Nodup) (hne : S ≠ []) :
    subwordOrdinal (wordsOver S) = ω ^ (ω ^ ((S.length - 1 : ℕ) : Ordinal)) := by sorry

theorem subwordOrdinal_univ (α : Type) [Fintype α] :
    subwordOrdinal (univ : Set (List α)) =
      if Fintype.card α = 0 then 1 else ω ^ (ω ^ ((Fintype.card α - 1 : ℕ) : Ordinal)) := by sorry

def natSub (S T : List ℕ) : Bool := S.all fun a => natMem a T

abbrev ChainAtom : Type := ℕ ⊕ (List ℕ × ℕ × ℕ)

abbrev Chain : Type := List ChainAtom

def atomAlpha (n : ℕ) (tr : TransList) : ChainAtom → List ℕ
  | Sum.inl c => [c]
  | Sum.inr (K, _, _) => sccAlpha n tr K

def atomRank (n q : ℕ) (tr : TransList) : ChainAtom → ℕ
  | Sum.inl _ => 0
  | Sum.inr (K, _, _) => sccRank n q tr K

def atomLang (tr : TransList) : ChainAtom → Set (List ℕ)
  | Sum.inl c => {[c]}
  | Sum.inr (K, p, p') => sccLang tr K p p'

def chainLang (tr : TransList) (P : Chain) : Set (List ℕ) := langConcat (P.map (atomLang tr))

def chainValid (n q : ℕ) (tr : TransList) (P : Chain) : Prop :=
  ∀ A ∈ P, match A with
    | Sum.inl c => c < n
    | Sum.inr (K, p, p') =>
      IsSCC tr K ∧ K.length ≤ q ∧ 1 ≤ sccRank n q tr K ∧ p ∈ K ∧ p' ∈ K

def chainAlpha (al : ChainAtom → List ℕ) (P : Chain) : List ℕ := P.flatMap al

def intervalAlpha (al : ChainAtom → List ℕ) (P : Chain) (lo hi : ℕ) : List ℕ :=
  ((P.drop lo).take (hi + 1 - lo)).flatMap al

def chainIndepAt (al : ChainAtom → List ℕ) (rk : ChainAtom → ℕ) (P : Chain) (i j : ℕ) : Bool :=
  let lo := min i j
  let hi := max i j
  if Nat.beq lo hi then false
  else
    match P[lo]?, P[hi]? with
    | some Ai, some Aj =>
      let ri := rk Ai
      let rj := rk Aj
      let U := intervalAlpha al P lo hi
      if Nat.blt rj ri then !natSub U (al Ai)
      else if Nat.blt ri rj then !natSub U (al Aj)
      else !(natSub U (al Ai) && natSub U (al Aj))
    | _, _ => false

theorem chainIndepAt_symm (al : ChainAtom → List ℕ) (rk : ChainAtom → ℕ) (P : Chain)
    (i j : ℕ) : chainIndepAt al rk P i j = chainIndepAt al rk P j i := by sorry

theorem chainIndepAt_lt_iff {al : ChainAtom → List ℕ} {rk : ChainAtom → ℕ} {P : Chain}
    {i j : ℕ} (hij : i < j) (hj : j < P.length) :
    chainIndepAt al rk P i j = true ↔
      let U := intervalAlpha al P i j; let h := hij.trans hj
      (rk P[j] < rk (P[i]'h) → ¬ ∀ a ∈ U, a ∈ al (P[i]'h)) ∧
      (rk (P[i]'h) < rk P[j] → ¬ ∀ a ∈ U, a ∈ al P[j]) ∧
      (rk (P[i]'h) = rk P[j] → ¬ ((∀ a ∈ U, a ∈ al (P[i]'h)) ∧ (∀ a ∈ U, a ∈ al P[j]))) := by sorry

def indexSetExp (rk : ChainAtom → ℕ) (P : Chain) (J : List ℕ) : ExpPoly := J.foldl (fun acc i =>
    match P[i]? with
    | some A => if Nat.blt 0 (rk A) then expPolyInsert (rk A - 1) 1 acc else acc
    | none => acc) []

def greedyRankPass (al : ChainAtom → List ℕ) (rk : ChainAtom → ℕ) (P : Chain)
    (kept : List ℕ) (r : ℕ) : List ℕ :=
  (List.range P.length).foldl (fun acc i =>
    match P[i]? with
    | some A =>
      if Nat.beq (rk A) r && acc.all (fun j => chainIndepAt al rk P i j) then acc ++ [i]
      else acc
    | none => acc) kept

def chainGreedyFrom (top lo : ℕ) (al : ChainAtom → List ℕ) (rk : ChainAtom → ℕ)
    (P : Chain) : List ℕ :=
  ((List.range (top + 1 - lo)).reverse.map (· + lo)).foldl (greedyRankPass al rk P) []

def chainGreedyExpWith (n : ℕ) (al : ChainAtom → List ℕ) (rk : ChainAtom → ℕ)
    (P : Chain) : ExpPoly :=
  indexSetExp rk P (chainGreedyFrom n 1 al rk P)

def chainGreedyExp (n q : ℕ) (tr : TransList) (P : Chain) : ExpPoly :=
  chainGreedyExpWith n (atomAlpha n tr) (atomRank n q tr) P

def isIndepClique (al : ChainAtom → List ℕ) (rk : ChainAtom → ℕ) (P : Chain)
    (J : List ℕ) : Bool :=
  J.all fun i =>
    match P[i]? with
    | some A => Nat.blt 0 (rk A) && J.all fun j => Nat.beq i j || chainIndepAt al rk P i j
    | none => false

def chainCliqueExp (n q : ℕ) (tr : TransList) (P : Chain) : ExpPoly :=
  let al := atomAlpha n tr
  let rk := atomRank n q tr
  ((List.range P.length).sublists.filter (isIndepClique al rk P)).foldl
    (fun best J => if expPolyLt best (indexSetExp rk P J) then indexSetExp rk P J else best) []

def splitAtIndicesAux (P : Chain) : ℕ → List ℕ → List (ℕ × Chain)
  | cur, [] => [(cur, P.drop cur)]
  | cur, i :: is => (cur, (P.drop cur).take (i - cur)) :: splitAtIndicesAux P (i + 1) is

def splitAtIndices (P : Chain) (idxs : List ℕ) : List (ℕ × Chain) := splitAtIndicesAux P 0 idxs

def chainForestAux (al : ChainAtom → List ℕ) (rk : ChainAtom → ℕ) : ℕ → Chain → ExpPoly
  | 0, _ => []
  | fuel + 1, P =>
    let sccs := (List.range P.length).filter fun i =>
      match P[i]? with | some A => Nat.blt 0 (rk A) | none => false
    if sccs.isEmpty then []
    else
      let U := chainAlpha al P
      let spans := sccs.filter fun i =>
        match P[i]? with | some A => natSub U (al A) | none => false
      if !spans.isEmpty then
        let R := spans.foldl (fun b i =>
          match P[i]? with | some A => max b (rk A) | none => b) 0
        let gapSum := (splitAtIndices P spans).foldl
          (fun acc g => expPolyNAdd acc (chainForestAux al rk fuel g.2)) []
        expPolyInsert (R - 1) 1 (expPolyGe gapSum (R - 1))
      else
        let cands := ((List.range (P.length - 1)).map (· + 1)).map fun s =>
          expPolyNAdd (chainForestAux al rk fuel (P.take s))
            (chainForestAux al rk fuel (P.drop s))
        match cands with
        | [] => []
        | h :: tl => tl.foldl (fun b x => if expPolyLt x b then x else b) h

def chainForestExp (n q : ℕ) (tr : TransList) (P : Chain) : ExpPoly :=
  chainForestAux (atomAlpha n tr) (atomRank n q tr) P.length P

theorem chainGreedyExp_le_chainCliqueExp (n q : ℕ) (tr : TransList) (P : Chain) :
    evalExpPoly (chainGreedyExp n q tr P) ≤ evalExpPoly (chainCliqueExp n q tr P) := by sorry

theorem chainForestExp_le_chainGreedyExp (n q : ℕ) (tr : TransList) (P : Chain) :
    evalExpPoly (chainForestExp n q tr P) ≤ evalExpPoly (chainGreedyExp n q tr P) := by sorry

theorem subwordOrdinal_chainLang_le_forest (n q : ℕ) {tr : TransList}
    (htn : ∀ e ∈ tr, e.2.1 < n) {P : Chain} (hP : chainValid n q tr P) :
    subwordOrdinal (chainLang tr P) ≤ ω ^ evalExpPoly (chainForestExp n q tr P) := by sorry

theorem clique_le_subwordOrdinal_chainLang (n q : ℕ) {tr : TransList}
    (htn : ∀ e ∈ tr, e.2.1 < n) {P : Chain} (hP : chainValid n q tr P) :
    ω ^ evalExpPoly (chainCliqueExp n q tr P) ≤ subwordOrdinal (chainLang tr P) := by sorry

theorem subwordOrdinal_chainLang (n q : ℕ) {tr : TransList} (htn : ∀ e ∈ tr, e.2.1 < n)
    {P : Chain} (hP : chainValid n q tr P) :
    chainForestExp n q tr P = chainGreedyExp n q tr P ∧
    chainCliqueExp n q tr P = chainGreedyExp n q tr P ∧
    subwordOrdinal (chainLang tr P) = ω ^ evalExpPoly (chainGreedyExp n q tr P) := by sorry

abbrev WPAtom : Type := ℕ ⊕ List ℕ

abbrev WordProd : Type := List WPAtom

def wpAtomLang : WPAtom → Set (List ℕ)
  | Sum.inl c => {[], [c]}
  | Sum.inr S => wordsOver S

def wpLang (W : WordProd) : Set (List ℕ) := langConcat (W.map wpAtomLang)

def wpValid (W : WordProd) : Prop :=
  ∀ A ∈ W, match A with | Sum.inl _ => True | Sum.inr S => S ≠ []

def chainToWP (n : ℕ) (tr : TransList) (P : Chain) : WordProd := P.map fun
    | Sum.inl c => Sum.inl c
    | Sum.inr (K, _, _) => Sum.inr (sccAlpha n tr K)

theorem downClosure_chainLang {n q : ℕ} {tr : TransList} (htn : ∀ e ∈ tr, e.2.1 < n) :
    ∀ {P : Chain},
      chainValid n q tr P → downClosure (chainLang tr P) = wpLang (chainToWP n tr P) ∧
       wpValid (chainToWP n tr P) := by sorry

theorem wpLang_directed : ∀ (W : WordProd) (us : List (List ℕ)), (∀ u ∈ us, u ∈ wpLang W) →
    ∃ w ∈ wpLang W, ∀ u ∈ us, u <+ w := by sorry

theorem wpLang_prime (W : WordProd) (Qs : List WordProd) (hn : ∀ Q ∈ Qs, ¬ wpLang W ⊆ wpLang Q) :
    ∃ w ∈ wpLang W, ∀ Q ∈ Qs, w ∉ wpLang Q := by sorry

def wpSubsetAux : ℕ → WordProd → WordProd → Bool
  | _, [], _ => true
  | _, _ :: _, [] => false
  | 0, _ :: _, _ :: _ => false
  | fuel + 1, Sum.inl c :: P, Sum.inl d :: Q =>
    if Nat.beq c d then wpSubsetAux fuel P Q else wpSubsetAux fuel (Sum.inl c :: P) Q
  | fuel + 1, Sum.inl c :: P, Sum.inr T :: Q =>
    if natMem c T then wpSubsetAux fuel P (Sum.inr T :: Q)
    else wpSubsetAux fuel (Sum.inl c :: P) Q
  | fuel + 1, Sum.inr S :: P, Sum.inl _ :: Q => wpSubsetAux fuel (Sum.inr S :: P) Q
  | fuel + 1, Sum.inr S :: P, Sum.inr T :: Q =>
    if natSub S T then wpSubsetAux fuel P (Sum.inr T :: Q)
    else wpSubsetAux fuel (Sum.inr S :: P) Q

def wpSubset (P Q : WordProd) : Bool := wpSubsetAux (P.length + Q.length) P Q

theorem wpSubset_iff {P Q : WordProd} (hP : wpValid P) :
    wpSubset P Q = true ↔ wpLang P ⊆ wpLang Q := by sorry

def wpEquiv (P Q : WordProd) : Bool := wpSubset P Q && wpSubset Q P

def expPolyEq (p q : ExpPoly) : Bool := !expPolyLt p q && !expPolyLt q p

theorem wpEquiv_iff {P Q : WordProd} (hP : wpValid P) (hQ : wpValid Q) :
    wpEquiv P Q = true ↔ wpLang P = wpLang Q := by sorry

abbrev IdealClass : Type := WordProd × ExpPoly

def insertIdealClass (W : WordProd) (e : ExpPoly) : List IdealClass → List IdealClass
  | [] => [(W, e)]
  | (W', e') :: cs =>
    if wpEquiv W W' then (W', if expPolyLt e' e then e else e') :: cs
    else (W', e') :: insertIdealClass W e cs

def mergeIdealClasses (items : List IdealClass) : List IdealClass :=
  items.foldl (fun acc x => insertIdealClass x.1 x.2 acc) []

def maxClassExp (cs : List IdealClass) : ExpPoly :=
  cs.foldl (fun b c => if expPolyLt b c.2 then c.2 else b) []

def peelClassesAux : ℕ → List IdealClass → OrdCNF
  | 0, _ => []
  | fuel + 1, cs =>
    if cs.isEmpty then []
    else
      let e := maxClassExp cs
      let emax := cs.filter fun c => expPolyEq c.2 e
      let rem := cs.filter fun c => !emax.any fun m => wpSubset c.1 m.1
      (e, emax.length) :: peelClassesAux fuel rem

def peelClasses (cs : List IdealClass) : OrdCNF := peelClassesAux cs.length cs

theorem peelClassesAux_spec :
    ∀ (fuel : ℕ) (cs : List IdealClass), cs.length ≤ fuel →
      (∀ c ∈ cs, wpValid c.1 ∧ expPolyNormal c.2) →
      cs.Pairwise (fun c₁ c₂ => wpLang c₁.1 ≠ wpLang c₂.1) →
      ∀ (fam : IdealClass → Set (List ℕ)),
        (∀ c ∈ cs, BddAlpha (fam c) ∧ downClosure (fam c) ⊆ wpLang c.1 ∧
          subwordOrdinal (fam c) ≤ ω ^ evalExpPoly c.2 ∧
          ∃ L0 ⊆ fam c, downClosure L0 = wpLang c.1 ∧ subwordOrdinal L0 = ω ^ evalExpPoly c.2) →
        ordCNFNormal (peelClassesAux fuel cs) ∧
        (∀ t ∈ peelClassesAux fuel cs, ∃ c ∈ cs, t.1 = c.2) ∧
        subwordOrdinal (⋃ c ∈ cs, fam c) = evalOrdCNF (peelClassesAux fuel cs) := by sorry

theorem subwordOrdinal_merge_peel {β : Type} (xs : List β) (toW : β → WordProd)
    (toE : β → ExpPoly) (toL : β → Set (List ℕ))
    (hsp : ∀ x ∈ xs, wpValid (toW x) ∧ expPolyNormal (toE x) ∧ BddAlpha (toL x) ∧
      downClosure (toL x) = wpLang (toW x) ∧ subwordOrdinal (toL x) = ω ^ evalExpPoly (toE x)) :
    let out := peelClasses (mergeIdealClasses (xs.map fun x => (toW x, toE x)))
    ordCNFNormal out ∧ subwordOrdinal (⋃ x ∈ xs, toL x) = evalOrdCNF out := by sorry

def condenseFrom (n q : ℕ) (trG : TransList) (acc : List ℕ) :
    ℕ → List ℕ → ℕ → List Chain
  | 0, _, _ => []
  | fuel + 1, rem, p =>
    let K := sccIn q trG rem p
    let nt := !(sccAlpha n trG K).isEmpty
    let exits := if nt then K else [p]
    let rem' := rem.filter fun u => !natMem u K
    let stopC : List Chain := (exits.filter fun p' => natMem p' acc).map fun p' =>
        if nt then [Sum.inr (K, p, p')] else []
    let stepC : List Chain := exits.flatMap fun p' =>
        let hd : Chain := if nt then [Sum.inr (K, p, p')] else []
        (trG.filter fun e => Nat.beq e.1 p' && natMem e.2.2 rem').flatMap fun e =>
          (condenseFrom n q trG acc fuel rem' e.2.2).map fun tl => hd ++ [Sum.inl e.2.1] ++ tl
    stopC ++ stepC

def condenseNFA : FinNFACode → TransList × List Chain
  | (n, q, tr, init, acc) =>
    let tr0 := tr.filter fun e => Nat.blt e.1 q && Nat.blt e.2.1 n && Nat.blt e.2.2 q
    let Q := List.range q
    let good := Q.filter fun v =>
      (init.any fun s => Nat.blt s q && natMem v (reachIn q tr0 Q s)) &&
      (acc.any fun r => Nat.blt r q && natMem r (reachIn q tr0 Q v))
    let trG := tr0.filter fun e => natMem e.1 good && natMem e.2.2 good
    let accG := acc.filter fun r => natMem r good
    let chains := (init.filter fun s => natMem s good).flatMap fun s =>
      condenseFrom n q trG accG q good s
    (trG, chains)

def computeNFAOrdinal : FinNFACode → OrdCNF
  | (n, q, tr, init, acc) =>
    let cd := condenseNFA (n, q, tr, init, acc)
    let tbl := sccRankTable n q cd.1 (List.range q)
    let row := (tbl[2 ^ n - 1]?).getD []
    let rk : ChainAtom → ℕ
      | Sum.inl _ => 0
      | Sum.inr (_, p, _) => (row[p]?).getD 0
    peelClasses (mergeIdealClasses (cd.2.map fun P =>
      (chainToWP n cd.1 P, chainGreedyExpWith n (atomAlpha n cd.1) rk P)))

theorem condenseFrom_spec (n q : ℕ) (trG : TransList) (acc : List ℕ) (htn : ∀ e ∈ trG, e.2.1 < n) :
    ∀ (fuel : ℕ) (rem : List ℕ), rem.Nodup → rem.length ≤ fuel → rem.length ≤ q → ∀ p ∈ rem,
      (∀ P ∈ condenseFrom n q trG acc fuel rem p, chainValid n q trG P ∧
        ∀ K s s', inr (K, s, s') ∈ P → K = sccIn q trG rem s ∧ s ∈ rem) ∧
      ({ w | ∃ r ∈ acc, r ∈ rem ∧ RunIn trG rem p w r } =
        ⋃ P ∈ condenseFrom n q trG acc fuel rem p, chainLang trG P) := by sorry

theorem subwordOrdinal_nfaLang_eq (M : FinNFACode) :
    ordCNFNormal (computeNFAOrdinal M) ∧
    subwordOrdinal (nfaLang M) = evalOrdCNF (computeNFAOrdinal M) := by sorry

def dfaLanguage : FinDFACode → Set (List ℕ)
  | (n, q, tr, s₀, acc) =>
    let step (s a : ℕ) : ℕ :=
      match tr.lookup (s, a) with
      | some t => if t < q then t else s
      | none => s
    { w : List ℕ | s₀ < q ∧ (∀ a ∈ w, a < n) ∧ w.foldl step s₀ ∈ acc }

def dfaToNFA : FinDFACode → FinNFACode
  | (n, q, tr, s₀, acc) =>
    let step (s a : ℕ) : ℕ :=
      match tr.lookup (s, a) with
      | some t => if Nat.blt t q then t else s
      | none => s
    let edges : TransList :=
      (List.range q).flatMap fun s => (List.range n).map fun a => (s, a, step s a)
    (n, q, edges, [s₀], acc.filter fun r => Nat.blt r q)

theorem nfaLang_dfaToNFA (D : FinDFACode) : nfaLang (dfaToNFA D) = dfaLanguage D := by sorry

def computeDFAOrdinal (D : FinDFACode) : OrdCNF := computeNFAOrdinal (dfaToNFA D)

theorem subwordOrdinal_dfaLanguage_eq (D : FinDFACode) :
    ordCNFNormal (computeDFAOrdinal D) ∧
    subwordOrdinal (dfaLanguage D) = evalOrdCNF (computeDFAOrdinal D) := by sorry

def computeNFAOrdinalCode (M : FinNFACode) : ℕ := encodeOrdCNF (computeNFAOrdinal M)

def computeDFAOrdinalCode (D : FinDFACode) : ℕ := encodeOrdCNF (computeDFAOrdinal D)

theorem primrec_computeNFAOrdinalCode : Primrec computeNFAOrdinalCode := by sorry

theorem primrec_computeDFAOrdinalCode : Primrec computeDFAOrdinalCode := by sorry

theorem computable_computeNFAOrdinalCode : Computable computeNFAOrdinalCode := by sorry

theorem computable_computeDFAOrdinalCode : Computable computeDFAOrdinalCode := by sorry

theorem mathoverflow_237188 :
    ∃ f : FinDFACode → ℕ, Primrec f ∧ Computable f ∧ ∀ M : FinDFACode, ∃ o : ONote,
        o.NF ∧ encodeONote o = f M ∧ subwordOrdinal (dfaLanguage M) = o.repr := by sorry

theorem mathoverflow_237188_nfa :
    ∃ f : FinNFACode → ℕ, Primrec f ∧ Computable f ∧ ∀ M : FinNFACode, ∃ o : ONote,
        o.NF ∧ encodeONote o = f M ∧ subwordOrdinal (nfaLang M) = o.repr := by sorry

abbrev FinMonoidCode : Type := ℕ × ℕ × List ((ℕ × ℕ) × ℕ) × ℕ × List ℕ × List ℕ

def monoidCodeToDFA : FinMonoidCode → FinDFACode
  | (n, m, mulTbl, one, gen, acc) =>
    (n, m, (List.range m).flatMap fun s => (List.range n).map fun a =>
      let ga := (gen[a]?).getD one
      ((s, a), match mulTbl.lookup (s, ga) with
        | some r => if Nat.blt r m then r else s | none => s), one, acc)

theorem mathoverflow_237188_monoid :
    ∃ f : FinMonoidCode → ℕ, Computable f ∧ ∀ C : FinMonoidCode, ∃ o : ONote,
        o.NF ∧ encodeONote o = f C ∧
          subwordOrdinal (dfaLanguage (monoidCodeToDFA C)) = o.repr := by sorry

def encodeMathlibDFA {α σ : Type} (n q : ℕ) (eα : α ≃ Fin n) (eσ : σ ≃ Fin q)
    (M : DFA α σ) [DecidablePred (· ∈ M.accept)] : FinDFACode :=
  let tr := (List.range q).flatMap fun s =>
    (List.range n).map fun a =>
      ((s, a), if h : s < q ∧ a < n then
        (eσ (M.step (eσ.symm ⟨s, h.1⟩) (eα.symm ⟨a, h.2⟩))).1 else s)
  let acc := (List.range q).filter fun s =>
    if hs : s < q then if eσ.symm ⟨s, hs⟩ ∈ M.accept then true else false else false
  (n, q, tr, (eσ M.start).1, acc)

theorem subwordOrdinal_mathlib_DFA {α σ : Type} {n q : ℕ} (eα : α ≃ Fin n) (eσ : σ ≃ Fin q)
    (D : DFA α σ) [DecidablePred (· ∈ D.accept)] :
    subwordOrdinal (D.accepts : Set (List α)) =
      evalOrdCNF (computeDFAOrdinal (encodeMathlibDFA n q eα eσ D)) := by sorry

theorem subwordOrdinal_mathlib_NFA {α σ : Type} {n q : ℕ} (eα : α ≃ Fin n)
    (eσ : Set σ ≃ Fin q) (M : NFA α σ) [DecidablePred (· ∈ M.toDFA.accept)] :
    subwordOrdinal (M.accepts : Set (List α)) =
      evalOrdCNF (computeDFAOrdinal (encodeMathlibDFA n q eα eσ M.toDFA)) := by sorry

theorem subwordOrdinal_mathlib_monoid {α M : Type} [Monoid M] {n m : ℕ}
    (eα : α ≃ Fin n) (eM : M ≃ Fin m) (g : α → M) (S : Set M) [DecidablePred (· ∈ S)] :
    subwordOrdinal { w : List α | (w.map g).prod ∈ S } =
      evalOrdCNF (computeDFAOrdinal
        (encodeMathlibDFA n m eα eM ⟨fun s a => s * g a, 1, S⟩)) := by sorry

def regexNFAState {α : Type} : RegularExpression α → Type
  | RegularExpression.zero => PEmpty
  | RegularExpression.epsilon => Unit
  | RegularExpression.char _ => Bool
  | RegularExpression.plus P Q => regexNFAState P ⊕ regexNFAState Q
  | RegularExpression.comp P Q => regexNFAState P ⊕ regexNFAState Q
  | RegularExpression.star P => Option (regexNFAState P)

instance regexNFAFintype {α : Type} : (P : RegularExpression α) → Fintype (regexNFAState P)
  | RegularExpression.zero => ⟨∅, fun x => x.elim⟩
  | RegularExpression.epsilon => PUnit.fintype
  | RegularExpression.char _ => Bool.fintype
  | RegularExpression.plus P Q =>
    @instFintypeSum _ _ (regexNFAFintype P) (regexNFAFintype Q)
  | RegularExpression.comp P Q =>
    @instFintypeSum _ _ (regexNFAFintype P) (regexNFAFintype Q)
  | RegularExpression.star P => @instFintypeOption _ (regexNFAFintype P)

def regexToMathlibNFA {α : Type} : (P : RegularExpression α) → NFA α (regexNFAState P)
  | RegularExpression.zero => { step := fun _ _ => ∅, start := ∅, accept := ∅ }
  | RegularExpression.epsilon => { step := fun _ _ => ∅, start := Set.univ, accept := Set.univ }
  | RegularExpression.char c =>
    { step := fun b a => { x | b = false ∧ a = c ∧ x = true }, start := {false}, accept := {true} }
  | RegularExpression.plus P Q =>
    let M₁ := regexToMathlibNFA P; let M₂ := regexToMathlibNFA Q
    { step := fun s a => Sum.casesOn s (fun p => Sum.inl '' M₁.step p a)
        (fun q => Sum.inr '' M₂.step q a)
      start := Sum.inl '' M₁.start ∪ Sum.inr '' M₂.start
      accept := Sum.inl '' M₁.accept ∪ Sum.inr '' M₂.accept }
  | RegularExpression.comp P Q =>
    let M₁ := regexToMathlibNFA P; let M₂ := regexToMathlibNFA Q
    { step := fun s a => Sum.casesOn s
        (fun p => Sum.inl '' M₁.step p a ∪
          { x | p ∈ M₁.accept ∧ ∃ q₀ ∈ M₂.start, ∃ q ∈ M₂.step q₀ a, x = Sum.inr q })
        (fun q => Sum.inr '' M₂.step q a)
      start := Sum.inl '' M₁.start
      accept := Sum.inr '' M₂.accept ∪
        { x | (∃ q₀ ∈ M₂.start, q₀ ∈ M₂.accept) ∧ ∃ p ∈ M₁.accept, x = Sum.inl p } }
  | RegularExpression.star P =>
    let M := regexToMathlibNFA P
    { step := fun s a => Option.casesOn s
        { x | ∃ p₀ ∈ M.start, ∃ p ∈ M.step p₀ a, x = some p }
        (fun p => some '' M.step p a ∪
          { x | p ∈ M.accept ∧ ∃ p₀ ∈ M.start, ∃ p' ∈ M.step p₀ a, x = some p' })
      start := {none}, accept := {none} ∪ some '' M.accept }

theorem subwordOrdinal_mathlib_regex {α : Type} {n q : ℕ} (eα : α ≃ Fin n)
    (P : RegularExpression α) (eσ : Set (regexNFAState P) ≃ Fin q)
    [DecidablePred (· ∈ (regexToMathlibNFA P).toDFA.accept)] :
    let D := encodeMathlibDFA n q eα eσ (regexToMathlibNFA P).toDFA
    subwordOrdinal (P.matches' : Set (List α)) = evalOrdCNF (computeDFAOrdinal D) ∧
    ∃ o : ONote, o.NF ∧ encodeONote o = computeDFAOrdinalCode D ∧
      subwordOrdinal (P.matches' : Set (List α)) = o.repr := by sorry

theorem realizableSpectrum_eq (α : Type) [Fintype α] :
    { o : Ordinal | ∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ),
      subwordOrdinal (M.accepts : Set (List α)) = o } =
    if Fintype.card α = 0 then ({0, 1} : Set Ordinal)
    else Iic (ω ^ ω ^ ((Fintype.card α - 1 : ℕ) : Ordinal)) := by sorry

theorem subwordOrdinal_avoiding_single {α : Type} [Fintype α] (w : List α) :
    subwordOrdinal ({ u : List α | ¬ w <+ u } : Set (List α)) =
      if w = [] then 0 else if Fintype.card α = 0 then 1
      else if Fintype.card α = 1 then (w.length : Ordinal)
      else ω ^ (ω ^ ((Fintype.card α - 2 : ℕ) : Ordinal) * (w.length : Ordinal)) := by sorry

def avoidingStateCount (ws : List (List ℕ)) : ℕ := ws.foldr (fun w acc => (w.length + 1) * acc) 1

def avoidingDecode : List (List ℕ) → ℕ → List ℕ
  | [], _ => []
  | w :: ws, s => (s % (w.length + 1)) :: avoidingDecode ws (s / (w.length + 1))

def avoidingEncode : List (List ℕ) → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | w :: ws, p :: ps => p + (w.length + 1) * avoidingEncode ws ps

def avoidingDFA (n : ℕ) (ws : List (List ℕ)) : FinDFACode :=
  let q := avoidingStateCount ws
  let tr := (List.range q).flatMap fun s =>
    let ps := avoidingDecode ws s
    (List.range n).map fun a =>
      let ps' := (ws.zip ps).map fun wp =>
        match wp.1[wp.2]? with
        | some c => if Nat.beq c a then wp.2 + 1 else wp.2
        | none => wp.2
      ((s, a), avoidingEncode ws ps')
  let acc := (List.range q).filter fun s =>
    (ws.zip (avoidingDecode ws s)).all fun wp => Nat.blt wp.2 wp.1.length
  (n, q, tr, 0, acc)

theorem dfaLanguage_avoidingDFA (n : ℕ) (ws : List (List ℕ)) :
    dfaLanguage (avoidingDFA n ws) = { u : List ℕ | (∀ a ∈ u, a < n) ∧ ∀ w ∈ ws, ¬ w <+ u } := by
  sorry

theorem subwordOrdinal_avoiding_finite (n : ℕ) (ws : List (List ℕ)) :
    subwordOrdinal { u : List ℕ | (∀ a ∈ u, a < n) ∧ ∀ w ∈ ws, ¬ w <+ u } =
      evalOrdCNF (computeDFAOrdinal (avoidingDFA n ws)) ∧
    ∃ o : ONote, o.NF ∧ encodeONote o = computeDFAOrdinalCode (avoidingDFA n ws) ∧
      subwordOrdinal { u : List ℕ | (∀ a ∈ u, a < n) ∧ ∀ w ∈ ws, ¬ w <+ u } = o.repr := by sorry

def finWords (n : ℕ) : ℕ → List (List (Fin n))
  | 0 => [[]]
  | N + 1 => (List.finRange n).flatMap fun a => (finWords n N).map (a :: ·)

noncomputable def langCountLen {n : ℕ} (L : Set (List (Fin n))) (N : ℕ) : ℕ :=
  ((finWords n N).filter fun w => @ite Bool (w ∈ L) (Classical.propDecidable _) true false).length

noncomputable def langCountLe {n : ℕ} (L : Set (List (Fin n))) (N : ℕ) : ℕ :=
  (List.range (N + 1)).foldr (fun k acc => langCountLen L k + acc) 0

theorem comment1_equinumerous_gap (n : ℕ) (hn : 2 ≤ n) :
    ∃ (σ1 σ2 : Type) (_ : Fintype σ1) (_ : Fintype σ2) (M1 : DFA (Fin n) σ1) (M2 : DFA (Fin n) σ2),
      (∀ N : ℕ, langCountLen (M1.accepts : Set (List (Fin n))) N =
        langCountLen (M2.accepts : Set (List (Fin n))) N) ∧
      subwordOrdinal (M1.accepts : Set (List (Fin n))) = ω ∧
      subwordOrdinal (M2.accepts : Set (List (Fin n))) = ω ^ (ω ^ ((n - 1 : ℕ) : Ordinal)) := by
  sorry

theorem comment1_growth_near_full (n : ℕ) (hn : 2 ≤ n) (p q : ℕ) (hq : 0 < q) (hp : p < n * q) :
    ∃ (M : ℕ) (σ : Type) (_ : Fintype σ) (D : DFA (Fin n) σ),
      n ≤ M ∧ subwordOrdinal (D.accepts : Set (List (Fin n))) = ω ∧
      ∀ k : ℕ,
        1 ≤ k → p ^ (k * M) < q ^ (k * M) * langCountLen (D.accepts : Set (List (Fin n))) (k * M)
    := by sorry

theorem comment1_full_growth_forces_top {n : ℕ} (hn : 1 ≤ n) {σ : Type} [Finite σ]
    (D : DFA (Fin n) σ) :
    ((∀ w : List (Fin n), ∃ u v, u ++ w ++ v ∈ (D.accepts : Set (List (Fin n)))) →
      subwordOrdinal (D.accepts : Set (List (Fin n))) = ω ^ ω ^ ((n - 1 : ℕ) : Ordinal)) ∧
    ((∀ m : ℕ, 1 ≤ m → ¬ ∀ k : ℕ,
        langCountLen (D.accepts : Set (List (Fin n))) (k * m) ≤ (n ^ m - 1) ^ k) →
      subwordOrdinal (D.accepts : Set (List (Fin n))) = ω ^ ω ^ ((n - 1 : ℕ) : Ordinal)) := by sorry

theorem comment1_polynomial_growth_bound {n : ℕ} {σ : Type} [Finite σ]
    (D : DFA (Fin n) σ) (d C N0 : ℕ)
    (hpoly : ∀ N ≥ N0, langCountLe (D.accepts : Set (List (Fin n))) N ≤ C * N ^ d) :
    subwordOrdinal (D.accepts : Set (List (Fin n))) < ω ^ ((d + 1 : ℕ) : Ordinal) := by sorry

theorem comment1_polynomial_growth_sharp (n d : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d) :
    ∃ (σ : Type) (_ : Fintype σ) (D : DFA (Fin n) σ),
      (∀ N : ℕ, langCountLe (D.accepts : Set (List (Fin n))) N ≤ (N + 1) ^ d) ∧
      subwordOrdinal (D.accepts : Set (List (Fin n))) = ω ^ (d : Ordinal) := by sorry

theorem comment1_downward_closed_regular {n : ℕ} (L : Set (List (Fin n)))
    (hdc : ∀ ⦃u v : List (Fin n)⦄, v ∈ L → u <+ v → u ∈ L) :
    ∃ ws : List (List ℕ), { u : List ℕ | ∃ v ∈ L,
                                         v.map Fin.val = u } = dfaLanguage (avoidingDFA n ws) ∧
      subwordOrdinal L = evalOrdCNF (computeDFAOrdinal (avoidingDFA n ws)) := by sorry

theorem comment1_downward_closed_subleading_pair :
    let L₁ : Set (List (Fin 3)) :=
      { u | ¬ ([2, 0] : List (Fin 3)) <+ u ∧ ¬ ([2, 1] : List (Fin 3)) <+ u }
    let L₂ : Set (List (Fin 3)) :=
      { u | ¬ ([1, 2] : List (Fin 3)) <+ u ∧ ¬ ([2, 1] : List (Fin 3)) <+ u }
    (∀ u v, v ∈ L₁ → u <+ v → u ∈ L₁) ∧
    (∀ u v, v ∈ L₂ → u <+ v → u ∈ L₂) ∧
    (∀ N : ℕ, langCountLen L₁ N = 2 ^ (N + 1) - 1 ∧ langCountLen L₂ N = 2 ^ (N + 1) - 1) ∧
    subwordOrdinal L₁ = ω ^ (ω + 1) ∧
    subwordOrdinal L₂ = ω ^ ω * 2 := by sorry

theorem comment1_downward_closed_multiplier_pair :
    let L₁ : Set (List (Fin 4)) :=
      { u | (∀ a ∈ u, a = 0 ∨ a = 1) ∨
        (∃ v, (∀ a ∈ v, a = 0 ∨ a = 1) ∧ (v ++ [2] = u ∨ (2 : Fin 4) :: v = u)) ∨ u = [3] }
    let L₂ : Set (List (Fin 4)) :=
      { u | (∀ a ∈ u, a = 0 ∨ a = 1) ∨ (∀ a ∈ u, a = 0 ∨ a = 2) ∨ (∀ a ∈ u, a = 3) }
    (∀ u v, v ∈ L₁ → u <+ v → u ∈ L₁) ∧
    (∀ u v, v ∈ L₂ → u <+ v → u ∈ L₂) ∧
    (∀ N : ℕ, langCountLen L₁ N = (if N = 0 then 1 else 2 ^ (N + 1)) ∧
      langCountLen L₂ N = (if N = 0 then 1 else 2 ^ (N + 1))) ∧
    subwordOrdinal L₁ = ω ^ ω * 3 + 1 ∧
    subwordOrdinal L₂ = ω ^ ω * 2 + ω := by sorry

end Mathoverflow237188

end
