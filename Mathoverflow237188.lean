module

public import Mathlib.Computability.NFA
public import Mathlib.Computability.Partrec
public import Mathlib.Computability.RegularExpressions
public import Mathlib.SetTheory.Ordinal.Notation

/-!
# Computing the Subword Ordinal of a Rational Language (MathOverflow 237188)

We resolve MathOverflow question 237188 (posed by Gro-Tsen), including Comments 1 and 2. For any
language `L` over a finite alphabet, let `subwordOrdinal L` denote its de Jongh-Parikh maximal
order type under the scattered subword ordering `List.Sublist`. We construct a total primitive
recursive (hence Turing-computable) algorithm `computeDFAOrdinalCode : FinDFACode → ℕ` (and NFA,
finite-monoid, and regular-expression counterparts) returning the exact Cantor-normal-form `ONote`
code of `subwordOrdinal L`, prove that the realizable regular spectrum over an `n`-letter alphabet
(`n ≥ 1`) is the closed initial segment `[0, ω ^ (ω ^ (n - 1))]`, give a closed form and general
product-DFA algorithm for subword-avoiding languages (Comment 2), and establish the complete
relationship between word-growth census and `subwordOrdinal L` (Comment 1).
-/

@[expose] public section

namespace Mathoverflow237188

open List Nat Ordinal Set Function Sum RegularExpression Fintype

private abbrev Pr := @Primrec
private abbrev RE := RegularExpression
private abbrev aD := @List.mem_cons_of_mem
private abbrev aC := @List.mem_cons_self
private abbrev aA := @List.mem_filter
private abbrev aM := @List.mem_range
private abbrev bC := @List.mem_singleton
private abbrev aF := @List.mem_map
private abbrev aP := @List.mem_append
private abbrev dE := @List.mem_toFinset
private abbrev aK := @List.getElem?_eq_getElem
private abbrev dU := @List.map_injective_iff
private abbrev iZ := @List.sublist_map_iff
private abbrev lH := @List.eq_replicate_iff
private abbrev crs := @List.count_replicate_self
private abbrev jN := @List.count_eq_zero
private abbrev lJ := @List.filter_eq_self
private abbrev cQ := @List.length_append
private abbrev jQ := @List.ne_nil_of_length_pos
private abbrev cS := @List.pairwise_cons
private abbrev dM := @List.nodup_cons
private abbrev cG := @Ordinal.opow_lt_opow_iff_right
private abbrev jS := @Ordinal.opow_le_opow_iff_right
private abbrev aX := Ordinal.one_lt_omega0
private abbrev bH := Ordinal.omega0_pos
private abbrev bY := @Ordinal.opow_pos
private abbrev bG := @Bool.eq_false_iff
private abbrev aY := @Bool.and_eq_true
private abbrev aZ := Bool.false_eq_true
private abbrev dX := @Classical.byContradiction
private abbrev iG := @Fin.val_injective
private abbrev bQ := @Subtype.ext
private abbrev cH := @Nat.lt_succ_iff
private abbrev fR := @Nat.le_mul_of_pos_right
private abbrev iH := @Nat.mul_le_mul_right
private abbrev lW := @Nat.mul_le_mul_left
private abbrev bM := Nat.succ_pos
private abbrev bX := Nat.zero_le
private abbrev aE := @List.mem_cons
private abbrev cX := @Set.mem_singleton_iff
private abbrev bZ := @Set.mem_iUnion₂
private abbrev dY := @Set.mem_biUnion
private abbrev jA := @List.mem_finRange
private abbrev jD := @List.nodup_finRange
private abbrev iN := @List.map_map
private abbrev lK := @List.all_eq_true
private abbrev bU := @List.foldl_cons
private abbrev fV := @List.foldl_append
private abbrev iU := @List.foldl_nil
private abbrev aQ := @List.mem_flatMap
private abbrev dZ := @List.map_cons
private abbrev jE := @List.count_append
private abbrev jT := @List.sublist_append_left
private abbrev dF := @List.sublist_append_right
private abbrev bF := @Nat.beq_eq
private abbrev aW := @Nat.blt_eq
private abbrev aU := @Nat.ble_eq
private abbrev asc := @Nat.add_sub_cancel
private abbrev tpp := Nat.two_pow_pos
private abbrev dN := @Fintype.card
private abbrev cZ := @Set.ext
private abbrev aS := @le_antisymm
private abbrev fB := @lt_of_not_ge
private abbrev bJ := @not_lt_of_ge
private abbrev fG := @le_of_not_gt
private abbrev fH := @lt_of_lt_of_le
private abbrev jF := @lt_of_le_of_ne
private abbrev aH := @congrArg
private abbrev fJ := @List.take_append_drop
private abbrev dP := @List.drop_eq_getElem_cons
private abbrev bP := @List.getElem_mem
private abbrev gmm := @List.mem_of_getElem?
private abbrev fC := @List.mem_of_mem_take
private abbrev fS := @List.mem_of_mem_drop
private abbrev jG := @List.mem_append_left
private abbrev iV := @List.mem_append_right
private abbrev fX := @List.exists_mem_of_ne_nil
private abbrev jU := @List.length_filter_le
private abbrev lY := @List.pairwise_lt_range
private abbrev dQ := @List.nodup_range
private abbrev jH := @List.cons_ne_nil
private abbrev jJ := @List.append_nil
private abbrev cL := @add_lt_add_iff_left
private abbrev jV := @map_congr_left
private abbrev lZ := @flatMap_congr
private abbrev fK := @Nat.lt_succ_self
private abbrev fY := @Nat.lt_succ_of_le
private abbrev dG := @_root_.mul_add_one
private abbrev lM := @Bool.eq_iff_iff
private abbrev fT := @List.toFinset_card_of_nodup
private abbrev jW := Nat.add_assoc
private abbrev fZ := Nat.mul_assoc
private abbrev cT := Nat.add_comm
private abbrev fP := Nat.mul_comm
private abbrev jX := Nat.add_mul
private abbrev fQ := Nat.pow_succ
private abbrev nal := @Nat.add_le_add
private abbrev jY := @Nat.mul_pos
private abbrev bV := @List.length_cons
private abbrev jK := @List.length_take
private abbrev lN := @List.length_drop
private abbrev dV := @List.nodup_singleton
private abbrev bK := @List.not_mem_nil
private abbrev jL := @List.flatMap_map
private abbrev lpo := @List.length_pos_of_ne_nil
private abbrev dD := @List.eq_nil_of_length_eq_zero
private abbrev aij := @List.append_inj_left'
private abbrev sul := @Set.subset_union_left
private abbrev sur := @Set.subset_union_right
private abbrev jZ := @Ordinal.type_eq
private abbrev lQ := @Ordinal.type_le_iff'
private abbrev oA := @Ordinal.le_iSup
private abbrev ois := @Ordinal.iSup_le
private abbrev cmi := @Cardinal.mk_le_aleph0_iff
private abbrev dW := @Primrec.succ
private abbrev iW := @Primrec.list_length
private abbrev iA := @Function.comp_def
private abbrev aJ := @List.append_assoc
private abbrev aR := @List.replicate
private abbrev cP := @lt_or_eq_of_le
private abbrev fD := @eq_or_lt_of_le
private abbrev cU := @List.mem_map_of_mem
private abbrev lR := @exists_add_of_le
private abbrev lA := @Nat.cast_le
private abbrev iB := @Nat.cast_lt
private abbrev dT := Nat.succ_mul
private abbrev iC := @Nat.le_of_not_lt
private abbrev nfs := @Nat.find_spec
private abbrev dH := @le_max_right
private abbrev iY := @le_max_left
private abbrev dK := @List.filter_cons
private abbrev lU := @List.append_sublist_append_left
private abbrev asr := @List.append_sublist_append_right
private abbrev iD := @Classical.choose_spec
private abbrev fU := @lt_trichotomy
private abbrev fF := @List.nil_sublist
private abbrev jM := @List.sublist_cons_self
private abbrev lB := @Ordinal.natCast_lt_omega0
private abbrev oB := @Ordinal.opow_mul_lt_opow
private abbrev lV := @Ordinal.opow_ne_zero
private abbrev lC := Ordinal.omega0_ne_zero
private abbrev oD := @Ordinal.lt_omega0_opow
private abbrev lF := @le_self_add
private abbrev lG := @List.length_range
private abbrev iE := @List.cons_append
private abbrev sng := @List.singleton_append
private abbrev fcl := @Finset.card_le_card
private abbrev pna := @Primrec.nat_add

def encodeONote : ONote → ℕ
  | ONote.zero => 0
  | ONote.oadd e n a => Nat.pair (encodeONote e) (Nat.pair n.1 (encodeONote a)) + 1

theorem encodeONote_injective : Function.Injective encodeONote := by
 intro o1
 induction o1 with
 | zero =>
   intro o2 h
   cases o2 with
   | zero => rfl
   | oadd e n a => simp [encodeONote] at h
 | oadd e1 n1 a1 ihe iha =>
   intro o2 h
   cases o2 with
   | zero => simp [encodeONote] at h
   | oadd e2 n2 a2 =>
     simp only [encodeONote, add_left_inj, Nat.pair_eq_pair] at h; obtain ⟨he, hn, ha⟩ := h
     rw [ihe he, PNat.eq hn, iha ha]

/-! ## Section 1. Two-Level Cantor Normal Forms, ONote Encoding, and Hessenberg Sum -/

abbrev ExpPoly : Type := List (ℕ × ℕ)
private abbrev EP := ExpPoly

abbrev OrdCNF : Type := List (ExpPoly × ℕ)

noncomputable def evalExpPoly : ExpPoly → Ordinal.{0}
  | [] => 0
  | (d, c) :: rest => ω ^ (d : Ordinal.{0}) * (c : Ordinal.{0}) + evalExpPoly rest

def expPolyNormal : ExpPoly → Prop
  | [] => True
  | (_, c) :: [] => 0 < c
  | (d₁, c₁) :: (d₂, c₂) :: rest =>
    0 < c₁ ∧ d₂ < d₁ ∧ expPolyNormal ((d₂, c₂) :: rest)
private theorem eE {d c : ℕ} {rT : EP} :
    expPolyNormal ((d, c) :: rT) ↔
      0 < c ∧ expPolyNormal rT ∧ ∀ p ∈ rT, p.1 < d := by
 induction rT generalizing d c with
 | nil => simp [expPolyNormal]
 | cons p2 tl ih =>
   rcases p2 with ⟨d2, c2⟩
   simp only [expPolyNormal, aE, forall_eq_or_imp]; rw [ih]; constructor
   · rintro ⟨hc, hd, h0, tL, aL⟩; exact ⟨hc, ⟨h0, tL, aL⟩, hd, fun p hp => lt_trans (aL p hp) hd⟩
   · rintro ⟨hc, ⟨h0, tL, aL⟩, hd, _⟩; exact ⟨hc, hd, h0, tL, aL⟩
private theorem gB :
    ∀ {p : EP} {b : ℕ}, expPolyNormal p → (∀ x ∈ p, x.1 < b) →
      evalExpPoly p < ω ^ (b : Ordinal.{0})
  | [], b, _, _ => by
    simp only [evalExpPoly]; exact bY (b : Ordinal.{0}) bH
  | (d, c) :: rT, b, hZ, lT => by
    rw [eE] at hZ
    rcases hZ with ⟨_, hR, aL⟩
    have hd : (d : Ordinal.{0}) < (b : Ordinal.{0}) :=
     iB.mpr (lT (d, c) aC)
    have hS : evalExpPoly rT < ω ^ (d : Ordinal.{0}) :=
     gB hR aL
    exact opow_mul_add_lt_opow (lB c) hS hd
private theorem yG {d c : ℕ} {rT : EP} (hc : 0 < c) :
    0 < evalExpPoly ((d, c) :: rT) := by
 simp only [evalExpPoly]; exact opow_mul_add_pos lC _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)) _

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
private theorem kB : ∀ {p q : EP}, expPolyNormal p → expPolyNormal q →
    expPolyLt p q = true → evalExpPoly p < evalExpPoly q
  | [], [], _, _, h => by cases h
  | [], _ :: _, _, hq, _ => yG (eE.mp hq).1
  | _ :: _, [], _, _, h => by cases h
  | (d1, c1) :: r1, (d2, c2) :: r2, hp, hq, h => by
    obtain ⟨_, h0, h1⟩ := eE.mp hp; obtain ⟨hc2, hr2, _⟩ := eE.mp hq
    simp only [expPolyLt] at h; split_ifs at h with l1 l2 m1 m2
    · exact (gB hp fun _ m => (aE.mp m).elim (fun e => e ▸ l1) (fun m =>
       (h1 _ m).trans l1)).trans_le
       ((by simpa using mul_le_mul_right (Nat.cast_le.mpr (show 1 ≤ c2 by omega)) (ω ^ (d2 :
             Ordinal.{0})) : ω ^ (d2 : Ordinal.{0}) ≤ ω ^ (d2 : Ordinal.{0}) * c2).trans
              le_self_add)
    · obtain rfl : d1 = d2 := by omega
      exact (opow_mul_add_lt_opow_mul (gB h0 h1) (iB.mpr m1)).trans_le lF
    · obtain ⟨rfl, rfl⟩ : d1 = d2 ∧ c1 = c2 := ⟨by omega, by omega⟩
      exact (cL _).mpr (kB h0 hr2 h)
private theorem xK (p q : EP) :
    expPolyLt p q = true ∨ p = q ∨ expPolyLt q p = true := by
 induction p generalizing q with
 | nil =>
   cases q with
   | nil => exact Or.inr (Or.inl rfl)
   | cons _ _ => exact Or.inl rfl
 | cons a r1 ih =>
   rcases a with ⟨d1, c1⟩
   cases q with
   | nil => exact Or.inr (Or.inr rfl)
   | cons b r2 =>
     rcases b with ⟨d2, c2⟩
     simp only [expPolyLt]; by_cases hd12 : d1 < d2
     · simp [hd12]
     · by_cases hd21 : d2 < d1
       · simp [hd12, hd21]
       · have hd : d1 = d2 := Nat.le_antisymm (Nat.not_lt.mp hd21) (Nat.not_lt.mp hd12); subst hd
         simp only [lt_irrefl, ↓reduceIte]; by_cases hc12 : c1 < c2
         · simp [hc12]
         · by_cases hc21 : c2 < c1
           · simp [hc12, hc21]
           · have hc : c1 = c2 := Nat.le_antisymm (Nat.not_lt.mp hc21) (Nat.not_lt.mp hc12)
             subst hc; simp only [lt_irrefl, ↓reduceIte]
             rcases ih r2 with h | rfl | h
             · exact Or.inl h
             · exact Or.inr (Or.inl rfl)
             · exact Or.inr (Or.inr h)
private theorem eW {p q : EP} (hp : expPolyNormal p) (hq : expPolyNormal q) :
    expPolyLt p q = true ↔ evalExpPoly p < evalExpPoly q := by
 constructor
 · exact kB hp hq
 · intro lT
   rcases xK p q with h | rfl | h
   · exact h
   · exact (lt_irrefl _ lT).elim
   · exact (lt_asymm lT (kB hq hp h)).elim
private theorem sW {p q : EP} (hp : expPolyNormal p) (hq : expPolyNormal q)
    (h : evalExpPoly p = evalExpPoly q) : p = q := by
 rcases xK p q with lT | eQ | gT
 · exact absurd h (LT.lt.ne (kB hp hq lT))
 · exact eQ
 · exact absurd h (ne_of_gt (kB hq hp gT))

def expPolyInsert (d c : ℕ) : ExpPoly → ExpPoly
  | [] => if c = 0 then [] else [(d, c)]
  | (d', c') :: rest =>
    if c = 0 then (d', c') :: rest
    else if d' < d then (d, c) :: (d', c') :: rest
    else if d = d' then (d', c' + c) :: rest
    else (d', c') :: expPolyInsert d c rest
private abbrev oW := expPolyInsert

def expPolyNAdd (p q : ExpPoly) : ExpPoly := q.foldl (fun acc x => expPolyInsert x.1 x.2 acc) p

def expPolyGe (p : ExpPoly) (r : ℕ) : ExpPoly := p.filter (fun x => Nat.ble r x.1)
private theorem eB1 {d c : ℕ} {p : EP} {x : ℕ × ℕ}
    (hx : x ∈ oW d c p) : x.1 = d ∨ x.1 ∈ p.map Prod.fst := by
 induction p with
 | nil =>
   simp only [expPolyInsert] at hx
   split_ifs at hx with hc
   · simp at hx
   · simp only [bC] at hx; subst hx; exact Or.inl rfl
 | cons a rT ih =>
   rcases a with ⟨d', c'⟩
   simp only [expPolyInsert] at hx
   split_ifs at hx with hc lT eQ
   · right; exact cU hx
   · rcases aE.mp hx with rfl | hx
     · exact Or.inl rfl
     · right; exact cU hx
   · rcases aE.mp hx with rfl | hx
     · exact Or.inr (aC)
     · right; exact aD _ (cU hx)
   · rcases aE.mp hx with rfl | hx
     · exact Or.inr aC
     · rcases ih hx with h | h
       · exact Or.inl h
       · exact Or.inr (aD _ h)
private theorem mT {d c : ℕ} {p : EP} (hp : expPolyNormal p) :
    expPolyNormal (oW d c p) := by
 induction p with
 | nil =>
   simp only [expPolyInsert]
   split_ifs with hc
   · trivial
   · simp [expPolyNormal, pos_of_ne_zero hc]
 | cons a rT ih =>
   rcases a with ⟨d', c'⟩
   have hp' := eE.mp hp
   rcases hp' with ⟨hc', hR, aL⟩
   simp only [expPolyInsert]
   split_ifs with hc lT eQ
   · exact hp
   · rw [eE]; refine ⟨pos_of_ne_zero hc, hp, ?_⟩
     intro x hx
     rcases aE.mp hx with rfl | hx
     · exact lT
     · exact lt_trans (aL x hx) lT
   · rw [eE]; exact ⟨by omega, hR, aL⟩
   · have hdd' : d < d' := by omega
     rw [eE]; refine ⟨hc', ih hR, ?_⟩
     intro x hx
     rcases eB1 hx with h | h
     · omega
     · rcases aF.mp h with ⟨y, hy, hyx⟩
       exact hyx ▸ aL y hy
private theorem mG {p q : EP} (hp : expPolyNormal p) :
    expPolyNormal (expPolyNAdd p q) := by
 unfold expPolyNAdd
 induction q generalizing p with
 | nil => exact hp
 | cons x tl ih => exact ih (mT hp)
private theorem zV {p : EP} (f : ℕ × ℕ → Bool) (hp : expPolyNormal p) :
    expPolyNormal (p.filter f) := by
 induction p with
 | nil => trivial
 | cons a rT ih =>
   rcases a with ⟨d, c⟩
   rw [eE] at hp
   rcases hp with ⟨hc, hR, aL⟩
   simp only [dK]; split_ifs
   · rw [eE]; exact ⟨hc, ih hR, fun x hx => aL x (mem_of_mem_filter hx)⟩
   · exact ih hR
private theorem kY {p : EP} (r : ℕ) (hp : expPolyNormal p) :
    expPolyNormal (expPolyGe p r) :=
  zV _ hp

def expPolyToONote : ExpPoly → ONote
  | [] => 0
  | (d, c) :: rest =>
    if hc : 0 < c then
      ONote.oadd (ONote.ofNat d) ⟨c, hc⟩ (expPolyToONote rest)
    else
      expPolyToONote rest
private theorem eA3 (d : ℕ) : (ONote.ofNat d).repr = (d : Ordinal.{0}) := by
 induction d with
 | zero => simp [ONote.ofNat]
 | succ k ih =>
   cases k with
   | zero => simp [ONote.ofNat]
   | succ m =>
     simp [ONote.ofNat, ONote.repr, Nat.succPNat]
private theorem eG7 (d : ℕ) : (ONote.ofNat d).NF := by
 cases d with
 | zero => exact ONote.NF.zero
 | succ k => exact ONote.NF.oadd_zero 0 ⟨k + 1, bM k⟩
private theorem tG :
    ∀ {p : EP}, expPolyNormal p →
      (expPolyToONote p).repr = evalExpPoly p ∧ (expPolyToONote p).NF
  | [], _ => ⟨rfl, ONote.NF.zero⟩
  | (d, c) :: rT, hp => by
    rw [eE] at hp
    rcases hp with ⟨hc, hR, aL⟩
    obtain ⟨rP, nF⟩ := tG hR
    simp only [expPolyToONote, dif_pos hc, ONote.repr, eA3, PNat.mk_coe, rP, evalExpPoly, true_and]
    refine ONote.NF.oadd (eG7 d) ⟨c, hc⟩ ?_
    apply ONote.NF.below_of_lt' _ nF
    rw [eA3, rP]; exact gB hR aL

noncomputable def evalOrdCNF : OrdCNF → Ordinal.{0}
  | [] => 0
  | (e, c) :: rest => ω ^ evalExpPoly e * (c : Ordinal.{0}) + evalOrdCNF rest

def ordCNFNormal : OrdCNF → Prop
  | [] => True
  | (e, c) :: rest =>
    expPolyNormal e ∧ 0 < c ∧ ordCNFNormal rest ∧ ∀ x ∈ rest, expPolyLt x.1 e = true
private theorem vJ : ∀ {x : OrdCNF}, ordCNFNormal x → ∀ t ∈ x, expPolyNormal t.1
  | [], _, _, ht => by simp at ht
  | (_, _) :: rT, ⟨he, _, hR, _⟩, _, ht => by
    rcases aE.mp ht with rfl | ht
    · exact he
    · exact vJ hR _ ht
private theorem qR :
    ∀ {x : OrdCNF} {b : Ordinal.{0}}, ordCNFNormal x →
      (∀ t ∈ x, evalExpPoly t.1 < b) → evalOrdCNF x < ω ^ b
  | [], b, _, _ => bY b bH
  | (e, c) :: rT, b, hx, lT => by
    rcases hx with ⟨he, _, hR, aL⟩
    have heb : evalExpPoly e < b := lT (e, c) aC; have hS : evalOrdCNF rT < ω ^ evalExpPoly e := by
     apply qR hR
     intro t ht; have h0 : expPolyNormal t.1 := vJ hR t ht; exact kB h0 he (aL t ht)
    exact opow_mul_add_lt_opow (lB c) hS heb

def ordCNFToONote : OrdCNF → ONote
  | [] => 0
  | (e, c) :: rest =>
    if hc : 0 < c then
      ONote.oadd (expPolyToONote e) ⟨c, hc⟩ (ordCNFToONote rest)
    else
      ordCNFToONote rest

/-- Exact evaluation and Cantor normal form of `ordCNFToONote c` for every normal `c : OrdCNF`. -/
theorem ordCNFToONote_repr_and_nf :
    ∀ {x : OrdCNF}, ordCNFNormal x →
      (ordCNFToONote x).repr = evalOrdCNF x ∧ (ordCNFToONote x).NF
  | [], _ => ⟨rfl, ONote.NF.zero⟩
  | (e, c) :: rT, hx => by
    rcases hx with ⟨he, hc, hR, aL⟩
    obtain ⟨h0, h3⟩ := tG he; obtain ⟨h1, h4⟩ := ordCNFToONote_repr_and_nf hR
    simp only [ordCNFToONote, dif_pos hc, ONote.repr, h0, PNat.mk_coe, h1, evalOrdCNF, true_and]
    refine ONote.NF.oadd h3 ⟨c, hc⟩ ?_
    apply ONote.NF.below_of_lt' _ h4
    rw [h0, h1]; apply qR hR
    intro t ht; have h2 : expPolyNormal t.1 := vJ hR t ht; exact kB h2 he (aL t ht)

private abbrev oNF := @ordCNFToONote_repr_and_nf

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
private theorem eB3 (d : ℕ) : encodeNatONote d = encodeONote (ONote.ofNat d) := by
 cases d <;> rfl
private theorem vP : ∀ p : EP, encodeExpPoly p = encodeONote (expPolyToONote p)
  | [] => rfl
  | (d, c) :: rT => by
    cases c with
    | zero => simp [encodeExpPoly, expPolyToONote, vP rT]
    | succ k =>
      simp [encodeExpPoly, expPolyToONote, eB3, vP rT, encodeONote]
private theorem encodeOrdCNF_eq : ∀ x : OrdCNF, encodeOrdCNF x = encodeONote (ordCNFToONote x)
  | [] => rfl
  | (e, c) :: rT => by
    cases c with
    | zero => simp [encodeOrdCNF, ordCNFToONote, encodeOrdCNF_eq rT]
    | succ k =>
      simp [encodeOrdCNF, ordCNFToONote, vP, encodeOrdCNF_eq rT, encodeONote]

def ordPairRel : Ordinal.{0} × Ordinal.{0} → Ordinal.{0} × Ordinal.{0} → Prop :=
  Prod.Lex (· < ·) (· < ·)

theorem ordPairRel_wf : WellFounded ordPairRel := WellFounded.prod_lex Ordinal.lt_wf Ordinal.lt_wf

noncomputable def ordNAddAux : Ordinal.{0} × Ordinal.{0} → Ordinal.{0} :=
  ordPairRel_wf.fix fun p rec =>
    max (⨆ a : { x : Ordinal.{0} // x < p.1 }, Order.succ (rec (a.1, p.2) (Prod.Lex.left _ _ a.2)))
      (⨆ b : { y : Ordinal.{0} // y < p.2 }, Order.succ (rec (p.1, b.1) (Prod.Lex.right _ b.2)))

noncomputable def ordNAdd (a b : Ordinal.{0}) : Ordinal.{0} := ordNAddAux (a, b)
private theorem eA8 (a b : Ordinal.{0}) :
    ordNAdd a b =
      max (⨆ x : { x : Ordinal.{0} // x < a }, Order.succ (ordNAdd x.1 b))
        (⨆ y : { y : Ordinal.{0} // y < b }, Order.succ (ordNAdd a y.1)) := by
 unfold ordNAdd ordNAddAux; rw [WellFounded.fix_eq]
private theorem gQ {a1 a2 : Ordinal.{0}} (h : a1 < a2) (b : Ordinal.{0}) :
    ordNAdd a1 b < ordNAdd a2 b := by
 rw [eA8 a2 b]; have : Small.{0} { x : Ordinal.{0} // x < a2 } := small_Iio a2
 exact fH (Order.lt_succ _) (le_max_of_le_left
  (oA (fun x : { x : Ordinal.{0} // x < a2 } => Order.succ (ordNAdd x.1 b)) ⟨a1, h⟩))
private theorem gH (a : Ordinal.{0}) {b1 b2 : Ordinal.{0}} (h : b1 < b2) :
    ordNAdd a b1 < ordNAdd a b2 := by
 rw [eA8 a b2]; have : Small.{0} { y : Ordinal.{0} // y < b2 } := small_Iio b2
 exact fH (Order.lt_succ _) (le_max_of_le_right
  (oA (fun y : { y : Ordinal.{0} // y < b2 } => Order.succ (ordNAdd a y.1)) ⟨b1, h⟩))
private theorem mA {a1 a2 : Ordinal.{0}} (h : a1 ≤ a2) (b : Ordinal.{0}) :
    ordNAdd a1 b ≤ ordNAdd a2 b := by
 rcases cP h with lT | rfl
 · exact le_of_lt (gQ lT b)
 · exact le_rfl
private theorem gU (a : Ordinal.{0}) {b1 b2 : Ordinal.{0}} (h : b1 ≤ b2) :
    ordNAdd a b1 ≤ ordNAdd a b2 := by
 rcases cP h with lT | rfl
 · exact le_of_lt (gH a lT)
 · exact le_rfl
private theorem kU {a b c : Ordinal.{0}} :
    ordNAdd a b ≤ c ↔
      (∀ a' < a, ordNAdd a' b < c) ∧ (∀ b' < b, ordNAdd a b' < c) := by
 have : Small.{0} { x : Ordinal.{0} // x < a } := small_Iio a
 have : Small.{0} { y : Ordinal.{0} // y < b } := small_Iio b
 rw [eA8 a b, max_le_iff, Ordinal.iSup_le_iff, Ordinal.iSup_le_iff]
 simp only [Order.succ_le_iff, Subtype.forall]

theorem ordNAdd_comm (a b : Ordinal.{0}) : ordNAdd a b = ordNAdd b a := by
 have h : ∀ p : Ordinal.{0} × Ordinal.{0}, ordNAdd p.1 p.2 = ordNAdd p.2 p.1 := fun p => by
  refine ordPairRel_wf.induction (C :=
    fun q => ordNAdd q.1 q.2 = ordNAdd q.2 q.1) p fun ⟨x, y⟩ ih => ?_
  apply aS
  · rw [kU]; refine ⟨fun x' hx => ?_, fun y' hy => ?_⟩
    · rw [ih (x', y) (Prod.Lex.left _ _ hx)]; exact gH y hx
    · rw [ih (x, y') (Prod.Lex.right _ hy)]; exact gQ hy x
  · rw [kU]; refine ⟨fun y' hy => ?_, fun x' hx => ?_⟩
    · rw [← ih (x, y') (Prod.Lex.right _ hy)]; exact gH x hy
    · rw [← ih (x', y) (Prod.Lex.left _ _ hx)]; exact gQ hx y
 exact h (a, b)
private abbrev oP := @ordNAdd_comm
private theorem kK (a : Ordinal.{0}) : ordNAdd a 0 = a := by
 refine Ordinal.lt_wf.induction (motive := fun x => ordNAdd x 0 = x) a fun x ih => ?_
 apply aS
 · rw [kU]
   refine ⟨fun x' hx => by
     rwa [ih x' hx], fun y hy => (not_lt.mpr (bot_le : (0 : Ordinal.{0}) ≤ y) hy).elim⟩
 · by_contra h
   have lT : ordNAdd x 0 < x := not_le.mp h; have h2 := gQ lT 0; rw [ih _ lT] at h2
   exact lt_irrefl _ h2
private theorem kG (a : Ordinal.{0}) : ordNAdd 0 a = a := by
 rw [oP, kK]

theorem ordNAdd_assoc (a b c : Ordinal) : ordNAdd (ordNAdd a b) c = ordNAdd a (ordNAdd b c) := by
 revert b c; refine Ordinal.lt_wf.induction (motive :=
   fun a => ∀ b c, ordNAdd (ordNAdd a b) c = ordNAdd a (ordNAdd b c)) a fun a ia b =>
    Ordinal.lt_wf.induction (motive :=
     fun b => ∀ c, ordNAdd (ordNAdd a b) c = ordNAdd a (ordNAdd b c)) b fun b ib c =>
      Ordinal.lt_wf.induction (motive :=
       fun c => ordNAdd (ordNAdd a b) c = ordNAdd a (ordNAdd b c)) c fun c ic => aS
  (kU.mpr ⟨fun u hu => fB fun h => not_le_of_gt hu (kU.mpr
   ⟨fun a' l => fB fun g => bJ (h.trans (mA g c)) (ia a' l b c ▸ gQ l _),
    fun b' l => fB fun g => bJ (h.trans (mA g c)) (ib b' l c ▸ gH a (gQ l c))⟩),
   fun c' l => (ic c' l).symm ▸ gH a (gH b l)⟩)
  (kU.mpr ⟨fun a' l => ia a' l b c ▸ gQ (gQ l b) c, fun v hv => fB fun h => not_le_of_gt hv (kU.mpr
    ⟨fun b' l => fB fun g => bJ (h.trans (gU a g)) (ib b' l c ▸ gQ (gH a l) c),
     fun c' l => fB fun g => bJ (h.trans (gU a g)) (ic c' l ▸ gH _ l)⟩)⟩)
private abbrev oN := @ordNAdd_assoc
private theorem sH {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
 cases hb : Nat.beq a b with | false => rfl | true => exact (h (bF.mp hb)).elim
private theorem zW {A B} {f g : B → A → B} {xs : List A} (b : B)
    (h : ∀ a x, x ∈ xs → f a x = g a x) : xs.foldl f b = xs.foldl g b := by
 induction xs generalizing b with
 | nil => rfl
 | cons x xs ih => rw [bU, bU, h b x aC]; exact ih _ fun a y m => h a y (aD _ m)
private theorem uQ {a1 a2 b1 b2 : Ordinal.{0}} (h1 : a1 ≤ a2) (h2 : b1 ≤ b2) :
    ordNAdd a1 b1 ≤ ordNAdd a2 b2 := (mA h1 b1).trans (gU a2 h2)
private theorem uT (a b : Ordinal.{0}) : a + b ≤ ordNAdd a b := by
 refine Ordinal.lt_wf.induction (motive := fun y => a + y ≤ ordNAdd a y) b fun y ih => ?_
 by_contra h
 have lT : ordNAdd a y < a + y := not_le.mp h
 rcases lt_or_ge (ordNAdd a y) a with ha | ha
 · have h0 : a ≤ ordNAdd a y := by
    simpa [kK] using gU a (bot_le : (0 : Ordinal.{0}) ≤ y)
   exact bJ h0 ha
 · obtain ⟨z, hz⟩ := lR ha; have h1 : z < y := (cL a).mp (hz ▸ lT)
   exact bJ (ih z h1) (hz ▸ gH a h1)
private theorem tX (g : Ordinal) :
    (∀ a b : Ordinal, a < ω ^ g → b < ω ^ g → ordNAdd a b < ω ^ g) ∧
    (∀ a b : Ordinal, b < ω ^ g → ordNAdd (ω ^ g + a) b = ω ^ g + ordNAdd a b) :=
  Ordinal.lt_wf.induction (motive := fun g =>
    (∀ a b : Ordinal, a < ω ^ g → b < ω ^ g → ordNAdd a b < ω ^ g) ∧
    (∀ a b : Ordinal, b < ω ^ g → ordNAdd (ω ^ g + a) b = ω ^ g + ordNAdd a b)) g fun g ihg => by
    have lT {a b} (ha : a < ω ^ g) (hb : b < ω ^ g) : ordNAdd a b < ω ^ g := by
     rcases eq_or_ne g 0 with rfl | hg
     · simp only [opow_zero, Order.lt_one_iff] at ha hb; simp [ha, hb, kK]
     · obtain ⟨u, hu, m, hau⟩ := (oD hg).mp ha; obtain ⟨v, hv, n, hbv⟩ := (oD hg).mp hb
       let w := max u v; have hw : w < g := max_lt hu hv
       let rec sT : ∀ {t} (k : ℕ), t < ω ^ w → ordNAdd (ω ^ w * k) t = ω ^ w * k + t
        | _, 0, _ => by simp [kG]
        | t, k + 1, ht => by
          have hc : ω ^ w * ((k + 1 : ℕ) : Ordinal) = ω ^ w + ω ^ w * k := by
           rw [show ((k + 1 : ℕ) : Ordinal) = 1 + (k : Ordinal) from by
             norm_cast; omega, mul_add, mul_one]
          rw [hc, (ihg w hw).2 _ _ ht, sT k ht, ← add_assoc, ← hc]
       let rec h0 : ∀ s p q : ℕ, p + q = s → ordNAdd (ω ^ w * p) (ω ^ w * q) ≤ ω ^ w * s
        | 0, p, q, h => by obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := ⟨by omega, by omega⟩; simp [kK]
        | s + 1, k1, k2, h => by
          have hh p q (hp : p + q = s + 1) x (hx : x < ω ^ w * p) :
           ordNAdd x (ω ^ w * q) < ω ^ w * ((s + 1 : ℕ) : Ordinal) := by
           rcases p with _ | p; · simp at hx
           rw [Nat.cast_succ, dG] at hx; rcases lt_or_ge x (ω ^ w * p) with hl | hi
           · exact (gQ hl _).trans_le ((h0 s p q (by omega)).trans
              (mul_le_mul_right (lA.mpr (by omega)) _))
           · obtain ⟨r, rfl⟩ := lR hi; have hr := (cL _).mp hx; rw [← sT p hr, oN, oP r, ← oN]
             exact (mA (h0 s p q (by omega)) r).trans_lt
              (by rw [sT s hr, Nat.cast_succ, dG]; exact (cL _).mpr hr)
          exact kU.mpr ⟨hh k1 k2 h, fun y hy => oP y _ ▸ hh k2 k1 (by omega) y hy⟩
       exact ((gQ (hau.trans_le (mul_le_mul_left (opow_le_opow_right bH (iY ..)) _)) _).trans
        (gH _ (hbv.trans_le (mul_le_mul_left (opow_le_opow_right bH (dH ..)) _)))
        |>.trans_le (h0 _ m n rfl)).trans (oB (lB _) hw)
    refine ⟨fun _ _ => lT, fun a b => ordPairRel_wf.induction (C := fun q : Ordinal × Ordinal =>
     q.2 < ω ^ g → ordNAdd (ω ^ g + q.1) q.2 = ω ^ g + ordNAdd q.1 q.2) (a, b) fun ⟨x, y⟩ ih hy =>
     aS (kU.mpr
      ⟨fun u hu => (lt_or_ge u (ω ^ g)).elim (fun h => (lT h hy).trans_le lF) fun h => by
       obtain ⟨x', rfl⟩ := lR h; have hx := (cL _).mp hu
       exact (ih (x', y) (.left _ _ hx) hy).symm ▸ (cL _).mpr (gQ hx y),
       fun y' hy' => (ih (x, y') (.right _ hy') (hy'.trans hy)).symm ▸
        (cL _).mpr (gH x hy')⟩) (by
      obtain ⟨z, hz⟩ := exists_add_of_le ((le_self_add (a := ω ^ g) (b := x)).trans (by
        simpa [kK] using gU (ω ^ g + x) (bot_le : (0 : Ordinal) ≤ y)))
      rw [hz]; refine (add_le_add_iff_left _).mpr (kU.mpr ?_)
      exact ⟨fun x' hx => (cL (ω ^ g)).mp
       (ih (x', y) (.left _ _ hx) hy ▸ hz ▸ gQ ((cL _).mpr hx) y),
       fun y' hy' => (cL (ω ^ g)).mp
        (ih (x, y') (.right _ hy') (hy'.trans hy) ▸ hz ▸ gH _ hy')⟩)⟩
private theorem eD {a b g : Ordinal.{0}} (ha : a < ω ^ g) (hb : b < ω ^ g) :
    ordNAdd a b < ω ^ g :=
  (tX g).1 a b ha hb
private theorem uG {g a b : Ordinal.{0}} (hb : b < ω ^ g) :
    ordNAdd (ω ^ g + a) b = ω ^ g + ordNAdd a b :=
  (tX g).2 a b hb
private theorem kS (g a : Ordinal.{0}) (c : ℕ) {b : Ordinal.{0}} (hb : b < ω ^ g) :
    ordNAdd (ω ^ g * (c : Ordinal.{0}) + a) b = ω ^ g * (c : Ordinal.{0}) + ordNAdd a b := by
 induction c generalizing a with
 | zero => simp
 | succ k ih =>
   have sP : ω ^ g * ((k + 1 : ℕ) : Ordinal.{0}) + a =
    ω ^ g * (k : Ordinal.{0}) + (ω ^ g + a) := by
    rw [Nat.cast_succ, dG, add_assoc]
   rw [sP, ih (ω ^ g + a), uG hb, ← add_assoc, ← dG, ← Nat.cast_succ]
private theorem eJ {g b : Ordinal.{0}} (c : ℕ) (hb : b < ω ^ g) :
    ordNAdd (ω ^ g * (c : Ordinal.{0})) b = ω ^ g * (c : Ordinal.{0}) + b := by
 simpa [kG] using kS g 0 c hb
private theorem eY (g : Ordinal) : ∀ c : ℕ,
    ordNAdd (ω ^ g) (ω ^ g * c) = ω ^ g * ((c + 1 : ℕ) : Ordinal)
  | 0 => by simp [kK]
  | k + 1 => aS (kU.mpr
     ⟨fun u hu => by rw [oP, eJ (k + 1) hu, Nat.cast_succ (k + 1), dG]; exact (cL _).mpr hu,
      fun v hv => (lt_or_ge v (ω ^ g * k)).elim
       (fun l => ((gH _ l).trans_eq (eY g k)).trans
        (mul_lt_mul_of_pos_left (iB.mpr (by omega)) (bY g bH))) fun h => by
        obtain ⟨r, rfl⟩ := lR h; have hr := (cL _).mp (by rwa [Nat.cast_succ, dG] at hv)
        rw [← eJ k hr, ← oN, eY g k, eJ (k + 1) hr, Nat.cast_succ (k + 1), dG]
        exact (cL _).mpr hr⟩)
     (by rw [Nat.cast_succ (k + 1), dG, oP]; exact uT ..)
private theorem qF (g : Ordinal.{0}) (c1 c2 : ℕ) :
    ordNAdd (ω ^ g * (c1 : Ordinal.{0})) (ω ^ g * (c2 : Ordinal.{0})) =
      ω ^ g * ((c1 + c2 : ℕ) : Ordinal.{0}) := by
 induction c1 generalizing c2 with
 | zero => simp [kG]
 | succ k ih =>
   have hk : ω ^ g * ((k + 1 : ℕ) : Ordinal.{0}) = ordNAdd (ω ^ g) (ω ^ g * (k : Ordinal.{0})) :=
    (eY g k).symm
   rw [hk, oN, ih c2, eY, Nat.succ_add]
private theorem mF (d c : ℕ) : ∀ {p : EP}, expPolyNormal p →
    evalExpPoly (oW d c p) = ordNAdd (ω ^ (d : Ordinal) * c) (evalExpPoly p)
  | [], _ => by
     simp only [expPolyInsert, evalExpPoly, kK]; split_ifs with h <;> simp [h, evalExpPoly]
  | (d', c') :: rs, hp => by
    obtain ⟨_, hr, ha⟩ := eE.mp hp; have hl := gB hr ha
    simp only [expPolyInsert]; split_ifs with hc h1 h2
    · simp [hc, kG]
    · exact (eJ c (gB hp fun _ m => (aE.mp m).elim (· ▸ h1) (fun m => (ha _ m).trans h1))).symm
    · subst h2; simp only [evalExpPoly, ← eJ c' hl, ← oN, qF, cT c c', eJ (c' + c) hl]
    · have hd : (ω : Ordinal.{0}) ^ (d : Ordinal.{0}) * c < ω ^ (d' : Ordinal.{0}) :=
       oB (lB c) (iB.mpr (by omega : d < d'))
      simp only [evalExpPoly, mF d c hr, ← eJ c' (eD hd hl),
       ← eJ c' hl, ← oN, oP (ω ^ (d' : Ordinal) * c')]
private theorem tQ {p q : EP} (hp : expPolyNormal p) (hq : expPolyNormal q) :
    evalExpPoly (expPolyNAdd p q) = ordNAdd (evalExpPoly p) (evalExpPoly q) := by
 unfold expPolyNAdd
 induction q generalizing p with
 | nil => simp [evalExpPoly, kK]
 | cons a tl ih =>
   rcases a with ⟨d, c⟩
   obtain ⟨_, tL, aL⟩ := eE.mp hq; have h0 : evalExpPoly tl < ω ^ (d : Ordinal.{0}) := gB tL aL
   simp only [bU, evalExpPoly]; rw [ih (mT hp) tL, mF d c hp,
    oP (ω ^ (d : Ordinal.{0}) * (c : Ordinal.{0})), oN,
    eJ c h0]
private noncomputable def gY : List Ordinal.{0} → Ordinal.{0}
  | [] => 0
  | x :: xs => ordNAdd x (gY xs)
private theorem tH {g : Ordinal.{0}} {xs : List Ordinal.{0}}
    (h : ∀ x ∈ xs, x < ω ^ g) : gY xs < ω ^ g := by
 induction xs with
 | nil => exact bY g bH
 | cons x xs ih =>
   exact eD (h x aC)
    (ih fun y hy => h y (aD _ hy))
private theorem zD (a : Ordinal.{0}) (k : ℕ) :
    gY (aR k (ω ^ a)) = ω ^ a * (k : Ordinal.{0}) := by
 induction k with
 | zero => simp [gY]
 | succ m ih =>
   simp only [replicate_succ, gY, ih, eY]
private theorem tJ {p : EP} (r : ℕ) (hp : expPolyNormal p) :
    ∃ lo : Ordinal.{0}, lo < ω ^ (r : Ordinal.{0}) ∧
      evalExpPoly p = evalExpPoly (expPolyGe p r) + lo := by
 induction p with
 | nil =>
   refine ⟨0, bY _ bH, ?_⟩
   simp [expPolyGe, evalExpPoly]
 | cons a rT ih =>
   rcases a with ⟨d, c⟩
   have hp' := eE.mp hp
   rcases hp' with ⟨_, hR, aL⟩
   simp only [expPolyGe, dK]; by_cases dR : r ≤ d
   · have hb : Nat.ble r d = true := aU.mpr dR; rw [hb]; obtain ⟨lo, lO, rQ⟩ := ih hR
     exact ⟨lo, lO, by
       change _ = ω ^ (d : Ordinal.{0}) * (c : Ordinal.{0}) + evalExpPoly (expPolyGe rT r) + lo; rw
        [add_assoc, ← rQ]; rfl⟩
   · have hb : Nat.ble r d = false := bG.mpr fun h => dR (aU.mp h)
     rw [hb]; have nL : rT.filter (fun x => Nat.ble r x.1) = [] := by
      rw [filter_eq_nil_iff]; intro x hx hbx; have := aL x hx; have := aU.mp hbx; omega
     rw [nL]; refine ⟨evalExpPoly ((d, c) :: rT), ?_, by simp [evalExpPoly]⟩
     apply gB hp
     intro x hx
     rcases aE.mp hx with rfl | hx
     · omega
     · exact lt_trans (aL x hx) (by omega)
private theorem eB5 {A : Type*} [DecidableEq A] {u v : List A} (h : u <+ v) (a : A) :
    u.count a ≤ v.count a :=
  h.count_le a
private theorem nB {A : Type*} [DecidableEq A] (a : A) :
    ∀ {u1 u2 v1 v2 : List A}, u1 ++ u2 <+ v1 ++ v2 → v1.count a < u1.count a → u2 <+ v2
  | u1, u2, [], v2, h, _ => (sublist_append_right u1 u2).trans (by simpa using h)
  | [], _, v1, _, _, lT => by simp at lT
  | x :: u1, u2, y :: v1, v2, h, lT => by
    simp only [iE] at h
    cases h with
    | cons _ h' =>
      apply nB a (u1 := x :: u1) h'
      rw [count_cons] at lT; omega
    | cons_cons _ h' =>
      apply nB a h'
      simp only [count_cons] at lT; omega
private theorem xY {A : Type*} [DecidableEq A] (a : A)
    {u1 u2 v1 v2 : List A} (h : u1 ++ u2 <+ v1 ++ v2) (lT : v2.count a < u2.count a) :
    u1 <+ v1 := by
 have h0 : u2.reverse ++ u1.reverse <+ v2.reverse ++ v1.reverse := by
  simpa [reverse_append] using reverse_sublist.mpr h
 have cN : v2.reverse.count a < u2.reverse.count a := by simpa using lT
 exact reverse_sublist.mp (nB a h0 cN)
private theorem wJ {A : Type*} [DecidableEq A] (a : A)
    {uL w uR vL zL v zR vR : List A}
    (h : uL ++ w ++ uR <+ vL ++ zL ++ v ++ zR ++ vR)
    (hL : vL.count a < uL.count a) (hR : vR.count a < uR.count a) :
    w <+ zL ++ v ++ zR := by
 have h1 : uL ++ (w ++ uR) <+ vL ++ (zL ++ v ++ zR ++ vR) := by simpa [append_assoc] using h
 have h2 : w ++ uR <+ (zL ++ v ++ zR) ++ vR := by
  simpa [append_assoc] using nB a h1 hL
 exact xY a h2 hR
private def mE {A : Type*} (Z : List A) : List (List A) → List A
  | [] => Z
  | w :: ws => Z ++ w ++ mE Z ws
private theorem nH {A : Type*} [DecidableEq A] (a : A) (Z : List A)
    {ws : List (List A)} (hws : ∀ w ∈ ws, w.count a = 0) :
    (mE Z ws).count a = (ws.length + 1) * Z.count a := by
 induction ws with
 | nil => simp [mE]
 | cons w ws ih =>
   have hw : w.count a = 0 := hws w aC
   have tL : (mE Z ws).count a = (ws.length + 1) * Z.count a := ih fun u hu => hws u (aD _ hu)
   simp only [mE, jE, hw, tL, bV, Nat.add_zero]; rw [dT (ws.length + 1), cT]
private theorem eA6 {A : Type*} (Z : List A) (ws1 : List (List A)) (w : List A)
    (ws2 : List (List A)) :
    mE Z (ws1 ++ w :: ws2) = mE Z ws1 ++ w ++ mE Z ws2 := by
 induction ws1 with
 | nil => simp [mE]
 | cons u us ih => simp [mE, ih, append_assoc]
private def sZ {A : Type*} (z : List A) : ℕ → List A
  | 0 => []
  | k + 1 => z ++ sZ z k
private theorem eD3 {A : Type*} (z : List A) (k : ℕ) :
    (sZ z k).length = k * z.length := by
 induction k with
 | zero => simp [sZ]
 | succ k ih => simp [sZ, ih, Nat.succ_mul, Nat.add_comm]
private theorem eD4 {A : Type*} [DecidableEq A] (z : List A) (k : ℕ) (a : A) :
    (sZ z k).count a = k * z.count a := by
 induction k with
 | zero => simp [sZ]
 | succ k ih => simp [sZ, ih, Nat.succ_mul, Nat.add_comm]

/-! ## Section 2. Higman's Lemma and de Jongh-Parikh Subword Ordinals (Theorem 1) -/

def IsWQO {β : Type*} (r : β → β → Prop) : Prop :=
  ∀ f : ℕ → β, ∃ i j : ℕ, i < j ∧ r (f i) (f j)

/-- Higman's lemma (1952): `List.Sublist` on `List α` is a well-quasi-order for finite `α`. -/
theorem higman_sublist {α : Type*} [Finite α] : IsWQO ((· <+ ·) : List α → List α → Prop) := by
 classical
 by_contra nT
 let h5 (f : ℕ → List α) := ∀ i j, i < j → ¬ f i <+ f j
 obtain ⟨f0, hf0⟩ : ∃ f, h5 f := by unfold IsWQO at nT; push Not at nT; exact nT
 let S (k : ℕ) (p : Fin k → List α) : Set ℕ :=
  { n | ∃ f, h5 f ∧ (∀ i : Fin k, f i.1 = p i) ∧ (f k).length = n }
 have hS : ∀ {k} (p : { p : Fin k → List α // ∃ f, h5 f ∧ ∀ i, f i.1 = p i }), (S k p.1).Nonempty :=
  fun ⟨_, f, h1, h2⟩ => ⟨_, f, h1, h2, rfl⟩
 let h3 {k : ℕ} (p : Fin k → List α) (w : List α) (i : Fin (k + 1)) : List α :=
  if h : i.1 < k then p ⟨i.1, h⟩ else w
 let ch : ∀ k, { p : Fin k → List α // ∃ f, h5 f ∧ ∀ i, f i.1 = p i } :=
  Nat.rec ⟨Fin.elim0, f0, hf0, fun i => Fin.elim0 i⟩ fun k pk =>
   let h := (nfs (hS pk)).choose_spec
   ⟨h3 pk.1 ((nfs (hS pk)).choose k), _, h.1, fun ⟨a, ha⟩ => by
    rcases fD (cH.mp ha) with rfl | hl
    · simp [h3]
    · simp [h3, hl, h.2.1 ⟨a, hl⟩]⟩
 let g (k : ℕ) := (ch (k + 1)).1 (Fin.last k)
 have h9 : ∀ (k : ℕ) (i : Fin k), (ch k).1 i = g i.1 := by
  intro k; induction k with
  | zero => intro i; exact i.elim0
  | succ k ih =>
    rintro ⟨a, ha⟩; rcases fD (cH.mp ha) with rfl | h
    · rfl
    · exact (dif_pos h).trans (ih ⟨a, h⟩)
 have h7 : h5 g := fun i j h8 => by
  obtain ⟨f, hf, hp⟩ := (ch (j + 1)).2
  have he (m) (hm : m < j + 1) : f m = g m := (hp ⟨m, hm⟩).trans (h9 _ ⟨m, hm⟩)
  exact he i (by omega) ▸ he j (fK j) ▸ hf i j h8
 have h4 : ∀ k, g k ≠ [] := fun k h => h7 k (k + 1) (fK k) (h ▸ fF _)
 obtain ⟨a0, ha0⟩ := Finite.exists_infinite_fiber fun k => (g k).head (h4 k)
 have h6 : ∀ m, ∃ k ≥ m, (g k).head (h4 k) = a0 := fun m => dX fun h =>
  (infinite_coe_iff.mp ha0) ((finite_lt_nat m).subset fun k hk =>
   Nat.lt_of_not_ge fun gE => h ⟨k, gE, hk⟩)
 let h0 : ℕ → ℕ := Nat.rec (h6 0).choose fun _ m => (h6 (m + 1)).choose
 have g0 : ∀ r, (g (h0 r)).head (h4 _) = a0 := fun r => by
  cases r with
  | zero => exact (h6 0).choose_spec.2
  | succ r => exact (h6 (h0 r + 1)).choose_spec.2
 have imo : StrictMono h0 := strictMono_nat_of_lt_succ fun r =>
  show h0 r < (h6 (h0 r + 1)).choose from (h6 (h0 r + 1)).choose_spec.1
 let f' (m : ℕ) : List α := if Nat.blt m (h0 0) then g m else (g (h0 (m - h0 0))).tail
 have hnb : ¬ h5 f' := fun hb => by
  have hfm : (f' (h0 0)).length ∈ S (h0 0) (ch (h0 0)).1 :=
   ⟨f', hb, fun i => (if_pos (aW.mpr i.2)).trans (h9 _ i).symm, rfl⟩
  have gE : (g (h0 0)).length = Nat.find (hS (ch (h0 0))) := by
   have sN : g (h0 0) = (nfs (hS (ch (h0 0)))).choose (h0 0) := dif_neg (Nat.lt_irrefl _)
   rw [sN]; exact (nfs (hS (ch (h0 0)))).choose_spec.2.2
  have lE : (g (h0 0)).length ≤ (f' (h0 0)).length := gE ▸ Nat.find_min' _ hfm
  have := length_pos_of_ne_nil (h4 (h0 0)); simp [f', blt_eq] at lE; omega
 obtain ⟨i, j, h8, hs⟩ : ∃ i j, i < j ∧ f' i <+ f' j := dX fun h =>
  hnb fun i j l hs => h ⟨i, j, l, hs⟩
 have nblt : ∀ {a b}, b ≤ a → Nat.blt a b = false := fun h =>
  bG.mpr fun e => Nat.not_lt.mpr h (aW.mp e)
 rcases lt_or_ge i (h0 0) with hi | hi
 · rcases lt_or_ge j (h0 0) with hj | hj
   · simp only [f', aW.mpr hi, aW.mpr hj, ↓reduceIte] at hs; exact h7 i j h8 hs
   · simp only [f', aW.mpr hi, nblt hj, aZ, ↓reduceIte] at hs
     exact h7 i _ (hi.trans_le (imo.monotone (bX _)))
      (hs.trans (cons_head_tail (h4 _) ▸ jM _ _))
 · simp only [f', nblt hi, nblt (hi.trans h8.le), aZ, ↓reduceIte] at hs
   refine h7 _ _ (imo (by omega : i - h0 0 < j - h0 0)) ?_
   rw [← cons_head_tail (h4 (h0 (i - h0 0))), ← cons_head_tail (h4 (h0 (j - h0 0))),
    g0, g0]; exact hs.cons_cons a0

private theorem qW {A : Type*} [Finite A] {L : Set (List A)}
    (r : L → L → Prop) [IsStrictTotalOrder L r]
    (eX : ∀ u v : L, u.1 <+ v.1 → u ≠ v → r u v) : IsWellOrder L r where
  wf := by
   by_contra nT
   have hex : ∃ x : L, ¬ Acc r x := by
    by_contra aL; push Not at aL; exact nT ⟨aL⟩
   have hT : ∀ x : { u : L // ¬ Acc r u }, ∃ y : { u : L // ¬ Acc r u }, r y.1 x.1 := by
    intro ⟨x, hx⟩; by_contra h; push Not at h
    exact hx (Acc.intro x fun y hy => by by_contra nA; exact h ⟨y, nA⟩ hy)
   let f : ℕ → { u : L // ¬ Acc r u } := fun k =>
    Nat.rec (motive := fun _ => { u : L // ¬ Acc r u }) ⟨Classical.choose hex, iD hex⟩
     (fun _ prev => Classical.choose (hT prev)) k
   have h0 : ∀ k, r (f (k + 1)).1 (f k).1 := fun k => by
    exact iD (hT (f k))
   have h1 : ∀ i j, i < j → r (f j).1 (f i).1 := by
    intro i j h3
    induction j with
    | zero => omega
    | succ j ih =>
      rcases fD (cH.mp h3) with rfl | lT
      · exact h0 i
      · exact _root_.trans (h0 j) (ih lT)
   obtain ⟨i, j, h3, hS⟩ := higman_sublist (fun k => (f k).1.1)
   have h2 := h1 i j h3
   exact asymm h2 (eX (f i).1 (f j).1 hS fun eQ => by rw [eQ] at h2; exact irrefl _ h2)

theorem exists_wellOrder_extending_sublist {α : Type*} [Finite α] (L : Set (List α)) :
    ∃ (r : L → L → Prop) (_ : IsWellOrder L r),
      ∀ u v : L, u.1 <+ v.1 → u ≠ v → r u v := by
 let r : L → L → Prop := fun u v =>
  u.1.length < v.1.length ∨ (u.1.length = v.1.length ∧ WellOrderingRel u v)
 have sO : IsStrictTotalOrder L r :=
  { trichotomous := fun u v h0 h3 => by
     rcases fU u.1.length v.1.length with h | h | h
     · exact (h0 (Or.inl h)).elim
     · rcases trichotomous_of WellOrderingRel u v with hw | eQ | hw
       · exact (h0 (Or.inr ⟨h, hw⟩)).elim
       · exact eQ
       · exact (h3 (Or.inr ⟨h.symm, hw⟩)).elim
     · exact (h3 (Or.inl h)).elim
    irrefl := fun u h => by
     rcases h with h | ⟨_, h⟩
     · exact lt_irrefl _ h
     · exact irrefl u h
    trans := fun u v w h1 h2 => by
     rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
     · exact Or.inl (lt_trans h1 h2)
     · exact Or.inl (e2 ▸ h1)
     · exact Or.inl (e1 ▸ h2)
     · exact Or.inr ⟨e1.trans e2, _root_.trans h1 h2⟩ }
 have eX : ∀ u v : L, u.1 <+ v.1 → u ≠ v → r u v := fun u v h0 nE =>
  Or.inl (jF h0.length_le fun hL => nE (bQ (h0.eq_of_length hL)))
 exact ⟨r, @qW α _ L r sO eX, eX⟩
private abbrev xWO := @exists_wellOrder_extending_sublist

def subwordTypeSet {α : Type} (L : Set (List α)) : Set Ordinal.{0} :=
  { o : Ordinal.{0} |
    ∃ (r : L → L → Prop) (hw : IsWellOrder L r), (∀ u v : L, u.1 <+ v.1 → u ≠ v → r u v) ∧
      o = @Ordinal.type L r hw }

noncomputable def subwordOrdinal {α : Type} (L : Set (List α)) : Ordinal.{0} :=
  sSup (subwordTypeSet L)
private theorem uK {A : Type} [Countable A] (L : Set (List A)) :
    BddAbove (subwordTypeSet L) := by
 refine ⟨(Order.succ Cardinal.aleph0).ord, ?_⟩
 rintro o ⟨r, hw, _, rfl⟩; apply le_of_lt
 rw [Cardinal.lt_ord]; rw [@card_type L r hw]; exact Order.lt_succ_of_le Cardinal.mk_le_aleph0
private theorem uJ {A : Type} [Finite A] (L : Set (List A)) :
    (subwordTypeSet L).Nonempty := by
 obtain ⟨r, hw, eX⟩ := xWO L; exact ⟨@type L r hw, r, hw, eX, rfl⟩
private theorem kD {A : Type} [Finite A] {L : Set (List A)}
    (r : L → L → Prop) (hw : IsWellOrder L r)
    (eX : ∀ u v : L, u.1 <+ v.1 → u ≠ v → r u v) :
    @type L r hw ≤ subwordOrdinal L :=
  le_csSup (uK L) ⟨r, hw, eX, rfl⟩
private theorem kF {A : Type} [Finite A] {L : Set (List A)} {b : Ordinal.{0}} :
    subwordOrdinal L ≤ b ↔ ∀ (r : L → L → Prop) (hw : IsWellOrder L r),
        (∀ u v : L, u.1 <+ v.1 → u ≠ v → r u v) → @type L r hw ≤ b := by
 constructor
 · intro h r hw eX; exact le_trans (kD r hw eX) h
 · intro h; apply csSup_le (uJ L)
   rintro o ⟨r, hw, eX, rfl⟩; exact h r hw eX

theorem subwordOrdinal_empty {α : Type} [Finite α] :
    subwordOrdinal (∅ : Set (List α)) = 0 := by
 apply aS _ (bot_le : (0 : Ordinal.{0}) ≤ _)
 rw [kF]; intro r hw _; have : IsWellOrder (∅ : Set (List α)) r := hw; simp
private abbrev oJ := @subwordOrdinal_empty
private theorem qN {A : Type} [Finite A] {L : Set (List A)} :
    subwordOrdinal L = 0 ↔ L = ∅ := by
 constructor
 · intro h; by_contra nE
   obtain ⟨w, hwL⟩ := nonempty_iff_ne_empty.mpr nE; obtain ⟨r, hw, eX⟩ := xWO L
   have : IsWellOrder L r := hw; have : Nonempty L := ⟨⟨w, hwL⟩⟩
   have pS : 0 < @type L r hw := pos_iff_ne_zero.mpr (type_ne_zero_iff_nonempty.mpr inferInstance)
   exact bJ (h ▸ kD r hw eX) pS
 · rintro rfl; exact oJ

theorem subwordOrdinal_singleton {α : Type} [Finite α] (w : List α) :
    subwordOrdinal ({w} : Set (List α)) = 1 := by
 obtain ⟨r, hw, eX⟩ := xWO ({w} : Set (List α)); apply aS
 · rw [kF]; intro r' hw' _; have : IsWellOrder ({w} : Set (List α)) r' := hw'
   have : Unique ↑({w} : Set (List α)) :=
    { toInhabited := ⟨⟨w, rfl⟩⟩, uniq := fun a => bQ a.2 }
   have : IsWellOrder ↑({w} : Set (List α)) r' := hw'; exact le_of_eq (type_eq_one_of_unique r')
 · have : Unique ↑({w} : Set (List α)) :=
    { toInhabited := ⟨⟨w, rfl⟩⟩, uniq := fun a => bQ a.2 }
   have : IsWellOrder ↑({w} : Set (List α)) r := hw; exact (type_eq_one_of_unique r) ▸ kD r hw eX
private abbrev oH := @subwordOrdinal_singleton
private theorem kV {α β : Type} [Finite α] [Finite β]
    {L1 : Set (List α)} {L2 : Set (List β)} (e : L1 ≃ L2)
    (he : ∀ u v : L1, u.1 <+ v.1 ↔ (e u).1 <+ (e v).1) :
    subwordOrdinal L1 = subwordOrdinal L2 := by
 have lE : ∀ {G δ : Type} [Finite G] [Finite δ] {A : Set (List G)} {B : Set (List δ)}
  (f : A ≃ B), (∀ u v : A, u.1 <+ v.1 ↔ (f u).1 <+ (f v).1) →
  subwordOrdinal A ≤ subwordOrdinal B := by
  intro G δ _ _ A B f hf; rw [kF]; intro r hw eX; have : IsWellOrder A r := hw
  let r' : B → B → Prop := fun x y => r (f.symm x) (f.symm y)
  let h1 : r ≃r r' :=
   { toEquiv := f
     map_rel_iff' := by intro u v; simp [r'] }
  have hw' : IsWellOrder B r' := h1.symm.toRelEmbedding.isWellOrder
  have hext' : ∀ x y : B, x.1 <+ y.1 → x ≠ y → r' x y := by
   intro x y hxy nE; apply eX
   · rw [hf, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hxy
   · intro h; exact nE (by have := congrArg (fun z : A => f z) h; simpa using this)
  have h0 : @type A r hw = @type B r' hw' := jZ.mpr ⟨h1⟩; rw [h0]; exact kD r' hw' hext'
 exact aS (lE e he) (lE e.symm fun x y => by
  simpa using (he (e.symm x) (e.symm y)).symm)
private theorem mH {A : Type} [Finite A] {L : Set (List A)}
    {b : Type} (s : b → b → Prop) [IsWellOrder b s]
    (f : b → L) (aN : ∀ x y : b, s x y → ¬ (f y).1 <+ (f x).1) :
    ∃ (r : L → L → Prop) (hw : IsWellOrder L r),
      (∀ u v : L, u.1 <+ v.1 → u ≠ v → r u v) ∧ type s ≤ @type L r hw := by
 classical
 have wF : WellFounded s := (inferInstance : IsWellOrder b s).wf
 let rk (u : L) : Option b :=
  if h : ∃ x, u.1 <+ (f x).1 then some (wF.min { x | u.1 <+ (f x).1 } h) else none
 let ltO : Option b → Option b → Prop
  | some x, some y => s x y | some _, none => True | none, _ => False
 have mO : ∀ {u v : L}, u.1 <+ v.1 → ¬ ltO (rk v) (rk u) := fun {u v} h3 h => by
  by_cases hv : ∃ x, v.1 <+ (f x).1
  · have hu : ∃ x, u.1 <+ (f x).1 := let ⟨x, hx⟩ := hv; ⟨x, h3.trans hx⟩
    simp only [rk, dif_pos hv, dif_pos hu, ltO] at h
    exact wF.not_lt_min { x | u.1 <+ (f x).1 } (h3.trans (wF.min_mem { x | v.1 <+ (f x).1 } hv)) h
  · simp [rk, dif_neg hv, ltO] at h
 have hrf : ∀ x, rk (f x) = some x := fun x => by
  have hx : ∃ y, (f x).1 <+ (f y).1 := ⟨x, .refl _⟩; simp only [rk, dif_pos hx, Option.some.injEq]
  exact (trichotomous_of s (wF.min _ hx) x).resolve_left
   (fun h => aN _ x h (wF.min_mem _ hx)) |>.resolve_right
   (wF.not_lt_min _ (show (f x).1 <+ (f x).1 from .refl _))
 have h0 : ∀ p q, ltO p q ∨ p = q ∨ ltO q p
  | none, none => Or.inr (Or.inl rfl) | some _, none => Or.inl trivial
  | none, some _ => Or.inr (Or.inr trivial)
  | some x, some y => (trichotomous_of s x y).imp id (Or.imp (aH some) id)
 obtain ⟨r0, h4, hext0⟩ := xWO L; have := h4
 let r (u v : L) := ltO (rk u) (rk v) ∨ rk u = rk v ∧ r0 u v
 have sO : IsStrictTotalOrder L r :=
  { trichotomous := fun u v h1 h2 => (h0 (rk u) (rk v)).elim (fun h => (h1 (Or.inl h)).elim)
     fun h => h.elim (fun e => (trichotomous_of r0 u v).resolve_left (fun l => h1 (Or.inr ⟨e, l⟩))
      |>.resolve_right fun l => h2 (Or.inr ⟨e.symm, l⟩)) fun h => (h2 (Or.inl h)).elim
    irrefl := fun u h => h.elim (by cases rk u <;> simp [ltO, irrefl]) fun h => irrefl u h.2
    trans := fun _ _ _ h1 h2 => match h1, h2 with
     | Or.inl a, Or.inl b => Or.inl (by
        revert a b; cases rk _ <;> cases rk _ <;> cases rk _ <;> simp only [ltO, imp_self,
          implies_true, IsEmpty.forall_iff, forall_const]; exact _root_.trans)
     | Or.inl a, Or.inr ⟨e, _⟩ => Or.inl (e ▸ a)
     | Or.inr ⟨e, _⟩, Or.inl b => Or.inl (e.symm ▸ b)
     | Or.inr ⟨e1, a⟩, Or.inr ⟨e2, b⟩ => Or.inr ⟨e1.trans e2, _root_.trans a b⟩ }
 have eX : ∀ u v : L, u.1 <+ v.1 → u ≠ v → r u v := fun u v h3 nE =>
  (h0 (rk u) (rk v)).elim Or.inl fun h =>
   Or.inr ⟨h.resolve_right (mO h3), hext0 u v h3 nE⟩
 have h5 : IsWellOrder L r := @qW A _ L r sO eX; have := h5
 exact ⟨r, h5, eX, lQ.mpr
  ⟨RelEmbedding.ofMonotone f fun {_ _} h => Or.inl (by simp only [hrf, ltO]; exact h)⟩⟩
private theorem eT {A : Type} [Finite A] {L : Set (List A)}
    {b : Type} (s : b → b → Prop) [IsWellOrder b s]
    (f : b → L) (aN : ∀ x y : b, s x y → ¬ (f y).1 <+ (f x).1) :
    type s ≤ subwordOrdinal L := by
 obtain ⟨r, hw, eX, lE⟩ := mH s f aN; exact le_trans lE (kD r hw eX)
private theorem nC {A : Type} [Finite A] {L : Set (List A)}
    (o : Ordinal.{0}) (f : o.ToType → List A) (hM : ∀ x, f x ∈ L)
    (aN : ∀ x y : o.ToType, x < y → ¬ f y <+ f x) :
    o ≤ subwordOrdinal L := by
 have h := eT ((· < ·) : o.ToType → o.ToType → Prop)
  (fun x => ⟨f x, hM x⟩) aN
 simpa using h

theorem subwordOrdinal_mono {α : Type} [Finite α] {L₁ L₂ : Set (List α)} (h : L₁ ⊆ L₂) :
    subwordOrdinal L₁ ≤ subwordOrdinal L₂ := by
 rw [kF]; intro r hw eX; have : IsWellOrder L₁ r := hw
 refine eT r (fun u => ⟨u.1, h u.2⟩) fun u v h0 hS => ?_
 have nE : v ≠ u := fun eQ => irrefl u (eQ ▸ h0)
 exact asymm h0 (eX v u hS nE)
private abbrev oE := @subwordOrdinal_mono

def notAbove {α : Type*} (L : Set (List α)) (x : List α) : Set (List α) :=
  { y ∈ L | ¬ x <+ y }
private abbrev oY := @notAbove
private theorem nG {A : Type} [Finite A] {L D : Set (List A)}
    (hDL : D ⊆ L) (hlow : ∀ u ∈ D, ∀ v ∈ L \ D, ¬ v <+ u)
    (r1 : D → D → Prop) (w1 : IsWellOrder D r1)
    (hext1 : ∀ u v : D, u.1 <+ v.1 → u ≠ v → r1 u v)
    (r2 : ↑(L \ D) → ↑(L \ D) → Prop) (w2 : IsWellOrder ↑(L \ D) r2)
    (hext2 : ∀ u v : ↑(L \ D), u.1 <+ v.1 → u ≠ v → r2 u v) :
    @type D r1 w1 + @type ↑(L \ D) r2 w2 ≤ subwordOrdinal L := by
 classical
 have : IsWellOrder D r1 := w1; have : IsWellOrder ↑(L \ D) r2 := w2
 let s : D ⊕ ↑(L \ D) → D ⊕ ↑(L \ D) → Prop := Sum.Lex r1 r2
 let f : D ⊕ ↑(L \ D) → L := Sum.elim (fun u => ⟨u.1, hDL u.2⟩) (fun v => ⟨v.1, v.2.1⟩)
 have aN : ∀ x y, s x y → ¬ (f y).1 <+ (f x).1 := by
  intro x y hxy hS
  cases hxy with
  | inl h =>
    rename_i u v
    exact asymm h (hext1 v u hS fun eQ => irrefl u (eQ ▸ h))
  | inr h =>
    rename_i u v
    exact asymm h (hext2 v u hS fun eQ => irrefl u (eQ ▸ h))
  | sep u v =>
    exact hlow u.1 u.2 v.1 v.2 hS
 simpa [s, type_sum_lex] using eT s f aN
private theorem mJ {G δ : Type} {r : δ → δ → Prop} [IsWellOrder δ r]
    (f : G → δ) (hf : Injective f) : IsWellOrder G (fun x y => r (f x) (f y)) :=
  RelEmbedding.isWellOrder ⟨⟨f, hf⟩, Iff.rfl⟩
private theorem qE {G : Type} (r : G → G → Prop) [IsWellOrder G r]
    {b : Ordinal.{0}} (h : ∀ x : G, typein r x < b) : type r ≤ b := by
 by_contra nT
 have lT : b < type r := not_le.mp nT
 let x : G := enum r ⟨b, lT⟩
 have htb : typein r x = b := by simp [x]
 exact lt_irrefl b (htb ▸ h x)
private theorem yZ {β : Type} (A B : Set β)
    (r : ↑(A ∪ B) → ↑(A ∪ B) → Prop) [hwo : IsWellOrder ↑(A ∪ B) r]
    (hwA : IsWellOrder A (fun x y : A => r ⟨x.1, Or.inl x.2⟩ ⟨y.1, Or.inl y.2⟩))
    (hwB : IsWellOrder B (fun x y : B => r ⟨x.1, Or.inr x.2⟩ ⟨y.1, Or.inr y.2⟩)) :
    type r ≤ ordNAdd (@type A _ hwA) (@type B _ hwB) := by
 have hC : ∀ p : Ordinal.{0} × Ordinal.{0}, ∀ (X Y : Set β) (s : ↑(X ∪ Y) → _ → Prop)
  (h3 : IsWellOrder _ s) (h0 : IsWellOrder X fun x y => s ⟨x.1, Or.inl x.2⟩ ⟨y.1, Or.inl y.2⟩)
  (h1 : IsWellOrder Y fun x y => s ⟨x.1, Or.inr x.2⟩ ⟨y.1, Or.inr y.2⟩),
  @type X _ h0 = p.1 → @type Y _ h1 = p.2 →
  @type _ s h3 ≤ ordNAdd p.1 p.2 := fun p =>
  ordPairRel_wf.induction (C := fun p => ∀ (X Y : Set β) (s : ↑(X ∪ Y) → ↑(X ∪ Y) → Prop)
   (h3 : IsWellOrder _ s) (h0 : IsWellOrder X fun x y => s ⟨x.1, Or.inl x.2⟩ ⟨y.1, Or.inl y.2⟩)
   (h1 : IsWellOrder Y fun x y => s ⟨x.1, Or.inr x.2⟩ ⟨y.1, Or.inr y.2⟩),
   @type X _ h0 = p.1 → @type Y _ h1 = p.2 →
   @type _ s h3 ≤ ordNAdd p.1 p.2) p fun ⟨o1, o2⟩ ih X Y s h3 h0 h1 hX hY => by
   have := h3; have := h0; have := h1; refine qE s fun u => ?_
   let X' : Set β := { z | ∃ h : z ∈ X, s ⟨z, Or.inl h⟩ u }
   let Y' : Set β := { z | ∃ h : z ∈ Y, s ⟨z, Or.inr h⟩ u }
   let toXY (a : ↑(X' ∪ Y')) : ↑(X ∪ Y) := ⟨a.1, a.2.imp Exists.choose Exists.choose⟩
   let s' (a b : ↑(X' ∪ Y')) := s (toXY a) (toXY b)
   have hws' : IsWellOrder _ s' := mJ toXY fun _ _ h => bQ (aH (·.1) h)
   have hwX' : IsWellOrder X' fun x y => s' ⟨x.1, Or.inl x.2⟩ ⟨y.1, Or.inl y.2⟩ :=
    mJ (r := s') (fun a : X' => ⟨a.1, Or.inl a.2⟩) fun _ _ h => bQ (aH (·.1) h)
   have hwY' : IsWellOrder Y' fun x y => s' ⟨x.1, Or.inr x.2⟩ ⟨y.1, Or.inr y.2⟩ :=
    mJ (r := s') (fun a : Y' => ⟨a.1, Or.inr a.2⟩) fun _ _ h => bQ (aH (·.1) h)
   have := hws'
   let o1' := @type X' _ hwX'; let o2' := @type Y' _ hwY'
   dsimp only at hX hY ⊢; have h5 : o1' ≤ o1 := by
    have := hwX'; have := h0; rw [← hX]
    exact lQ.mpr
     ⟨⟨⟨fun x : X' => (⟨x.1, x.2.choose⟩ : X), fun _ _ h => bQ (aH (·.1) h)⟩, Iff.rfl⟩⟩
   have h6 : o2' ≤ o2 := by
    have := hwY'; have := h1; rw [← hY]
    exact lQ.mpr
     ⟨⟨⟨fun y : Y' => (⟨y.1, y.2.choose⟩ : Y), fun _ _ h => bQ (aH (·.1) h)⟩, Iff.rfl⟩⟩
   rw [show typein s u = type s' from jZ.mpr
    ⟨{ toFun := fun v => ⟨v.1.1, v.1.2.imp (⟨·, v.2⟩) (⟨·, v.2⟩)⟩
       invFun := fun w => ⟨toXY w, w.2.elim Exists.choose_spec Exists.choose_spec⟩
       left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }⟩]
   rcases u.2 with hu | hu
   · have h4 : o1' < o1 := by
      have := hwX'; have := h0; rw [← hX]
      let rX (a b : X) := s ⟨a.1, Or.inl a.2⟩ ⟨b.1, Or.inl b.2⟩
      have e : o1' = type (Subrel rX (rX · ⟨u.1, hu⟩)) := jZ.mpr
       ⟨{ toFun := fun x : X' => ⟨⟨x.1, x.2.choose⟩, x.2.choose_spec⟩
          invFun := fun v => ⟨v.1.1, v.1.2, v.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }⟩
      exact e.trans_lt (typein_lt_type rX ⟨u.1, hu⟩)
     exact ((ih _ (.left _ _ h4) X' Y' s' hws' hwX' hwY' rfl rfl).trans
      (gU _ h6)).trans_lt (gQ h4 o2)
   · have h2 : o2' < o2 := by
      have := hwY'; have := h1; rw [← hY]
      let rY (a b : Y) := s ⟨a.1, Or.inr a.2⟩ ⟨b.1, Or.inr b.2⟩
      have e : o2' = type (Subrel rY (rY · ⟨u.1, hu⟩)) := jZ.mpr
       ⟨{ toFun := fun y : Y' => ⟨⟨y.1, y.2.choose⟩, y.2.choose_spec⟩
          invFun := fun v => ⟨v.1.1, v.1.2, v.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }⟩
      exact e.trans_lt (typein_lt_type rY ⟨u.1, hu⟩)
     exact (cP h5).elim
      (fun h => ((ih _ (.left _ _ h) X' Y' s' hws' hwX' hwY' rfl rfl).trans_lt
       (gQ h _)).trans (gH _ h2))
      fun e => (ih _ (.right _ h2) X' Y' s' hws' hwX' hwY' e rfl).trans_lt (gH _ h2)
 exact hC (@type A _ hwA, @type B _ hwB) A B r hwo hwA hwB rfl rfl

theorem subwordOrdinal_union_le {α : Type} [Finite α] (L₁ L₂ : Set (List α)) :
    subwordOrdinal (L₁ ∪ L₂) ≤ ordNAdd (subwordOrdinal L₁) (subwordOrdinal L₂) := by
 rw [kF]; intro r hw eX; have : IsWellOrder ↑(L₁ ∪ L₂) r := hw
 let r1 : L₁ → L₁ → Prop := fun x y => r ⟨x.1, Or.inl x.2⟩ ⟨y.1, Or.inl y.2⟩
 let r2 : L₂ → L₂ → Prop := fun x y => r ⟨x.1, Or.inr x.2⟩ ⟨y.1, Or.inr y.2⟩
 have w1 : IsWellOrder L₁ r1 :=
  mJ (r := r) (fun a => ⟨a.1, Or.inl a.2⟩)
   fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)
 have w2 : IsWellOrder L₂ r2 :=
  mJ (r := r) (fun b => ⟨b.1, Or.inr b.2⟩)
   fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)
 have h1 : @type L₁ r1 w1 ≤ subwordOrdinal L₁ := kD r1 w1 fun u v h0 nE =>
   eX ⟨u.1, Or.inl u.2⟩ ⟨v.1, Or.inl v.2⟩ h0 fun h =>
    nE (Subtype.ext (by simpa using congrArg Subtype.val h))
 have h2 : @type L₂ r2 w2 ≤ subwordOrdinal L₂ := kD r2 w2 fun u v h0 nE =>
   eX ⟨u.1, Or.inr u.2⟩ ⟨v.1, Or.inr v.2⟩ h0 fun h =>
    nE (Subtype.ext (by simpa using congrArg Subtype.val h))
 exact le_trans (yZ L₁ L₂ r w1 w2)
  (le_trans (mA h1 _) (gU _ h2))
private abbrev oF := @subwordOrdinal_union_le
private theorem tT {A B : Type} [Finite A] (xs : List B)
    (F : B → Set (List A)) :
    subwordOrdinal (⋃ x ∈ xs, F x) ≤ gY (xs.map fun x => subwordOrdinal (F x)) := by
 induction xs with
 | nil => simp [gY, subwordOrdinal_empty]
 | cons x xs ih =>
   have eQ : (⋃ y ∈ x :: xs, F y) = F x ∪ ⋃ y ∈ xs, F y := by ext w; simp
   rw [eQ]; exact le_trans (oF _ _) (gU _ ih)
private theorem wA {A : Type} [Finite A] (L : Set (List A))
    (_ : L.Nonempty) :
    ∃ D ⊆ L, subwordOrdinal D = subwordOrdinal L ∧
      ∀ x ∈ D, subwordOrdinal (oY D x) < subwordOrdinal D := by
 by_contra nT
 push Not at nT
 have hT : ∀ D : { S : Set (List A) // S ⊆ L ∧ subwordOrdinal S = subwordOrdinal L },
  ∃ x ∈ D.1, subwordOrdinal (oY D.1 x) = subwordOrdinal L := by
  intro D; obtain ⟨x, hx, gE⟩ := nT D.1 D.2.1 D.2.2
  have lE : subwordOrdinal (oY D.1 x) ≤ subwordOrdinal D.1 := oE fun _ hy => hy.1
  exact ⟨x, hx, (aS lE gE).trans D.2.2⟩
 let seq : ℕ → { S : Set (List A) // S ⊆ L ∧ subwordOrdinal S = subwordOrdinal L } :=
  fun k => Nat.rec ⟨L, Set.Subset.rfl, rfl⟩
   (fun _ prev =>
    let x := Classical.choose (hT prev)
    have hx := iD (hT prev)
    ⟨oY prev.1 x, fun _ hy => prev.2.1 hy.1, hx.2⟩) k
 let w : ℕ → List A := fun k => Classical.choose (hT (seq k))
 have h1 : ∀ k, w k ∈ (seq k).1 := fun k => (iD (hT (seq k))).1
 have h0 : ∀ i j, i < j → (seq j).1 ⊆ oY (seq i).1 (w i) := by
  intro i j h2
  induction j with
  | zero => omega
  | succ j ih =>
    rcases fD (cH.mp h2) with rfl | lT
    · exact Set.Subset.rfl
    · exact fun u hu => ih lT hu.1
 obtain ⟨i, j, h2, hS⟩ := higman_sublist w; exact (h0 i j h2 (h1 j)).2 hS
private theorem yH (o : Ordinal.{0}) : o ≠ 0 →
    ∃ a0 g : Ordinal.{0}, o = a0 + ω ^ g ∧ (a0 = 0 ∨ ω ^ g ≤ a0) ∧ ∀ b < ω ^ g, ordNAdd a0 b = a0 +
      b :=
  Ordinal.lt_wf.induction (motive := fun o => o ≠ 0 → ∃ a0 g : Ordinal.{0}, o = a0 + ω ^ g ∧
    (a0 = 0 ∨ ω ^ g ≤ a0) ∧ ∀ b < ω ^ g, ordNAdd a0 b = a0 + b) o fun x ih hx => by
    let g0 := log ω x; let r := x % ω ^ g0; have hz := lV g0 lC
    have h0 : x = ω ^ g0 * (x / ω ^ g0) + r := (Ordinal.div_add_mod x _).symm
    obtain ⟨c, hc⟩ :=
      lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt hz).mp (opow_add_one ω g0 ▸ lt_opow_succ_log_self aX
       x))
    have h1 : r < ω ^ g0 := Ordinal.mod_lt x hz
    rcases c with _ | c
    · exact (bJ (opow_log_le_self ω hx) (by
        conv_lhs => rw [h0, hc]
        simpa using h1)).elim
    rcases eq_or_ne r 0 with hr | hr
    · refine ⟨ω ^ g0 * (c : Ordinal), g0, by rw [h0, hc, hr, add_zero, Nat.cast_succ, dG],
        by cases c with | zero => exact Or.inl (by simp)
                        | succ k => exact Or.inr (by
                          simpa using mul_le_mul_right (Nat.cast_le.mpr (Nat.succ_pos k)) (ω ^ g0)),
        fun _ => eJ c⟩
    · obtain ⟨a1, g, he, _, ha⟩ := ih r (h1.trans_le (opow_log_le_self ω hx)) hr
      have hg : g < g0 :=
        fB fun h => bJ (he ▸ (opow_le_opow_right bH h).trans (le_add_left le_rfl)) h1
      exact ⟨ω ^ g0 * ((c + 1 : ℕ) : Ordinal) + a1, g, by rw [h0, hc, he, add_assoc],
        Or.inr ((opow_le_opow_right omega0_pos hg.le).trans ((Ordinal.le_mul_left _
          (by simp)).trans
           le_self_add)),
        fun b hb => by rw [kS g0 a1 (c + 1) (hb.trans ((cG aX).mpr hg)), ha b hb, add_assoc]⟩
private theorem vE {o : Ordinal.{0}}
    (hlim : Order.IsSuccLimit o) (cD : o.card ≤ Cardinal.aleph0) :
    ∃ f : ℕ → Ordinal.{0}, (∀ k, f k < o) ∧ ⨆ k : ℕ, f k = o := by
 have : Countable o.ToType := by
  rw [← cmi]; simpa using cD
 have : Nonempty o.ToType := nonempty_toType_iff.mpr (ne_of_gt hlim.bot_lt)
 obtain ⟨g, sJ⟩ := exists_surjective_nat o.ToType
 let f : ℕ → Ordinal.{0} := fun k => typein ((· < ·) : o.ToType → o.ToType → Prop) (g k)
 have lT : ∀ k, f k < o := fun k => by
  simpa [f] using typein_lt_type ((· < ·) : o.ToType → o.ToType → Prop) (g k)
 refine ⟨f, lT, aS (ois fun k => le_of_lt (lT k)) ?_⟩
 by_contra nT
 have hlt' : (⨆ k : ℕ, f k) < o := not_le.mp nT
 have sC : Order.succ (⨆ k : ℕ, f k) < o := hlim.succ_lt hlt'
 let x : o.ToType := enum ((· < ·) : o.ToType → o.ToType → Prop)
  ⟨Order.succ (⨆ k : ℕ, f k), by simpa using sC⟩
 obtain ⟨k, hk⟩ := sJ x; have hfk : f k = Order.succ (⨆ m : ℕ, f m) := by
  simp only [f, hk, x]
  exact typein_enum ((· < ·) : o.ToType → o.ToType → Prop) (h := by simpa using sC)
 exact bJ (oA f k) (hfk ▸ Order.lt_succ _)
private theorem kM {A : Type} [Finite A] {L : Set (List A)}
    (r : L → L → Prop) [IsWellOrder L r]
    (eX : ∀ u v : L, u.1 <+ v.1 → u ≠ v → r u v) (u : L) :
    typein r u ≤ subwordOrdinal (oY L u.1) := by
 let s : { v : L // r v u } → { v : L // r v u } → Prop := fun a b => r a.1 b.1
 have : IsWellOrder { v : L // r v u } s :=
  mJ (r := r) Subtype.val Subtype.val_injective
 exact eT s
  (fun v => ⟨v.1.1, v.1.2, fun huv =>
   asymm v.2 (eX u v.1 huv fun h => by
    have h1 : r v.1 u := v.2; rw [← h] at h1; exact irrefl u h1)⟩)
  fun a b h2 hS =>
   asymm h2 (eX b.1 a.1 hS fun h => by
    have h0 : r a.1 b.1 := h2; rw [h] at h0; exact irrefl _ h0)
private theorem zX {ι : Type} [Countable ι] (f : ι → Ordinal.{0})
    (hf : ∀ i, (f i).card ≤ Cardinal.aleph0) : (⨆ i, f i).card ≤ Cardinal.aleph0 := by
 classical
 let s := ⨆ i, f i
 have hex : ∀ y : s.ToType, ∃ i : ι,
  typein ((· < ·) : s.ToType → s.ToType → Prop) y < f i := by
  intro y; have hy : typein ((· < ·) : s.ToType → s.ToType → Prop) y < s := by
   simpa [s] using typein_lt_type ((· < ·) : s.ToType → s.ToType → Prop) y
  by_contra aL; push Not at aL; exact bJ (ois aL) hy
 let g : s.ToType → Σ i : ι, (f i).ToType := fun y =>
  let i := Classical.choose (hex y)
  have hi := iD (hex y)
  ⟨i, enum ((· < ·) : (f i).ToType → (f i).ToType → Prop) ⟨_, by simpa using hi⟩⟩
 have h0 : Injective g := by
  intro y1 y2 h; have hi : Classical.choose (hex y1) = Classical.choose (hex y2) := aH Sigma.fst h
  let i := Classical.choose (hex y1)
  have _ := hi; have h12 : ∀ (p q : Σ j : ι, (f j).ToType), p = q →
   typein ((· < ·) : (f p.1).ToType → (f p.1).ToType → Prop) p.2 =
   typein ((· < ·) : (f q.1).ToType → (f q.1).ToType → Prop) q.2 := by
   rintro p _ rfl; rfl
  have h1 : typein ((· < ·) : (f (g y1).1).ToType → _ → Prop) (g y1).2 =
   typein ((· < ·) : s.ToType → s.ToType → Prop) y1 :=
   typein_enum _ (h := by simpa using Classical.choose_spec (hex y1))
  have h2 : typein ((· < ·) : (f (g y2).1).ToType → _ → Prop) (g y2).2 =
   typein ((· < ·) : s.ToType → s.ToType → Prop) y2 :=
   typein_enum _ (h := by simpa using Classical.choose_spec (hex y2))
  have h12' := h12 (g y1) (g y2) h
  exact (typein ((· < ·) : s.ToType → s.ToType → Prop)).injective
   (h1.symm.trans (h12'.trans h2))
 have : ∀ i : ι, Countable (f i).ToType := fun i => by
  rw [← Cardinal.mk_le_aleph0_iff]; simpa using hf i
 have : Countable (Σ i : ι, (f i).ToType) := inferInstance
 have hc : Countable s.ToType := Injective.countable h0
 simpa [s] using Cardinal.mk_le_aleph0_iff.mpr hc
private theorem yC {g : Ordinal.{0}} (hg : g ≠ 0) :
    Order.IsSuccLimit (ω ^ g) := by
 have h1 : (1 : Ordinal.{0}) < ω ^ g := by
  rw [← opow_zero ω]; exact (cG aX).mpr (pos_iff_ne_zero.mpr hg)
 refine ⟨fun mN => bJ (mN h1.le) h1, fun a ha => ?_⟩
 refine ha.2 (Order.lt_succ a) ?_
 calc Order.succ a = a + 1 := Order.succ_eq_add_one a
   _ ≤ ordNAdd a 1 := uT a 1
   _ < ω ^ g := eD ha.lt h1

/-- Theorem 1 (de Jongh-Parikh 1977): `subwordOrdinal L` is attained by a linear extension. -/
theorem subwordOrdinal_attained {α : Type} [Finite α] (L : Set (List α)) :
    ∃ (r : L → L → Prop) (hw : IsWellOrder L r),
      (∀ u v : L, u.1 <+ v.1 → u ≠ v → r u v) ∧ @Ordinal.type L r hw = subwordOrdinal L := by
 have hG : ∀ o (S : Set (List α)), subwordOrdinal S = o →
  ∃ (r : S → S → Prop) (hw : IsWellOrder S r),
   (∀ u v : S, u.1 <+ v.1 → u ≠ v → r u v) ∧ @type S r hw = o := fun o =>
  Ordinal.lt_wf.induction (motive := fun o => ∀ (S : Set (List α)), subwordOrdinal S = o →
   ∃ (r : S → S → Prop) (hw : IsWellOrder S r),
    (∀ u v : S, u.1 <+ v.1 → u ≠ v → r u v) ∧ @type S r hw = o) o fun o ih S hS => by
   suffices ∃ (r : S → S → Prop) (hw : IsWellOrder S r),
    (∀ u v : S, u.1 <+ v.1 → u ≠ v → r u v) ∧ o ≤ @type S r hw from
    let ⟨r, hw, he, hg⟩ := this
    ⟨r, hw, he, aS (hS ▸ kD r hw he) hg⟩
   have gG : ∀ {T : Set (List α)} {x}, x < subwordOrdinal T →
    ∃ (r : T → T → Prop) (hw : IsWellOrder T r),
     (∀ u v : T, u.1 <+ v.1 → u ≠ v → r u v) ∧ x < @type T r hw :=
    fun h => let ⟨_, ⟨r, w, e, rfl⟩, g⟩ := (lt_csSup_iff (uK _) (uJ _)).mp h; ⟨r, w, e, g⟩
   rcases eq_or_ne o 0 with rfl | ho
   · obtain ⟨r, hw, he⟩ := xWO S; exact ⟨r, hw, he, bot_le⟩
   · obtain ⟨D, dS, dO, dL⟩ := wA S
      (nonempty_iff_ne_empty.mpr fun e => ho (hS ▸ qN.mpr e))
     rw [hS] at dO; rw [dO] at dL; obtain ⟨a0, g, h0, aG, aB⟩ := yH o ho
     rcases eq_or_ne g 0 with rfl | hg
     · rw [opow_zero] at h0; obtain ⟨r, hw, he, hg⟩ := gG (hS ▸ h0 ▸ lt_add_one a0)
       exact ⟨r, hw, he, h0 ▸ Order.add_one_le_iff.mpr hg⟩
     · rcases eq_or_ne a0 0 with rfl | ha0
       · rw [zero_add] at h0; have cD : (ω ^ g).card ≤ Cardinal.aleph0 := by
          rw [← h0]; refine (card_le_card (dO ▸ kF.mpr fun r hw he => by
           have := hw; exact qE r fun x =>
            (kM r he x).trans_lt ((Order.lt_succ _).trans_le
             (oA (fun y : D => Order.succ (subwordOrdinal (oY D y.1)))
              x)))).trans (zX _ fun x => ?_)
          obtain ⟨rx, hwx, _, htx⟩ := ih _ (dL x.1 x.2) _ rfl
          rw [Order.succ_eq_add_one, card_add, card_one, ← htx, @card_type _ rx hwx]
          exact (_root_.add_le_add Cardinal.mk_le_aleph0 Cardinal.one_lt_aleph0.le).trans (by simp)
         obtain ⟨b, bL, bS⟩ := vE (yC hg) cD
         have sT : ∀ (U : { T : Set (List α) // T ⊆ D ∧ subwordOrdinal T = ω ^ g }) (k : ℕ),
          ∃ u ∈ U.1, b k ≤ subwordOrdinal (oY U.1 u) ∧
           subwordOrdinal { y ∈ U.1 | u <+ y } = ω ^ g := fun U k => by
          obtain ⟨r, hw, he, hg'⟩ := gG (U.2.2.symm ▸ bL k); have := hw
          let u : U.1 := enum r ⟨b k, hg'⟩
          have aL : subwordOrdinal (oY U.1 u.1) < ω ^ g :=
           (oE (L₂ := oY D u.1) fun _ h => ⟨U.2.1 h.1, h.2⟩).trans_lt (h0 ▸ dL u.1 (U.2.1 u.2))
          refine ⟨u.1, u.2, (by simp [u] : typein r u = b k) ▸ kM r he u,
           aS ((oE (L₂ := U.1) fun _ h => h.1).trans_eq U.2.2)
            (fG fun hl => bJ (by
             have h := oF (oY U.1 u.1) { y ∈ U.1 | u.1 <+ y }
             rwa [show notAbove U.1 u.1 ∪ { y ∈ U.1 | u.1 <+ y } = U.1 from cZ fun y =>
              ⟨fun h => h.elim (·.1) (·.1), fun hy => (Classical.em (u.1 <+ y)).elim
               (fun s => Or.inr ⟨hy, s⟩) fun s => Or.inl ⟨hy, s⟩⟩, U.2.2] at h)
             (eD aL hl))⟩
         let Us : ℕ → { T : Set (List α) // T ⊆ D ∧ subwordOrdinal T = ω ^ g } :=
          Nat.rec ⟨D, fun _ h => h, h0 ▸ dO⟩ fun k p =>
           ⟨{ y ∈ p.1 | (sT p k).choose <+ y }, fun _ h => p.2.1 h.1,
            (sT p k).choose_spec.2.2⟩
         let uk (k) := (sT (Us k) k).choose
         let Ak (k) := oY (Us k).1 (uk k)
         let rec h8 : ∀ m k, m < k → ∀ y ∈ (Us k).1, uk m <+ y
          | _, 0, h => by omega
          | m, k + 1, h => (fD (cH.mp h)).elim
             (fun e => e ▸ fun _ hy => hy.2) fun l y hy => h8 m k l y hy.1
         have aT (k) := ih (subwordOrdinal (Ak k)) ((oE (L₂ :=
           oY D (uk k)) fun _ h => ⟨(Us k).2.1 h.1, h.2⟩).trans_lt
          (dL _ ((Us k).2.1 (sT (Us k) k).choose_spec.1))) (Ak k) rfl
         let rk (k) := (aT k).choose
         have wK (k) : IsWellOrder (Ak k) (rk k) := (aT k).choose_spec.choose
         have sP (k) := (aT k).choose_spec.choose_spec
         let sR (p q : Σ k, Ak k) := p.1 < q.1 ∨ ∃ e : p.1 = q.1, rk q.1 (e ▸ p.2) q.2
         have : Std.Trichotomous sR := ⟨fun ⟨m, a⟩ ⟨k, b⟩ h1 h2 => by
          rcases fU m k with h | rfl | h
          · exact (h1 (Or.inl h)).elim
          · exact (trichotomous_of (rk m) a b).elim (fun h => (h1 (Or.inr ⟨rfl, h⟩)).elim)
             fun h => h.elim (aH _) fun h => (h2 (Or.inr ⟨rfl, h⟩)).elim
          · exact (h2 (Or.inl h)).elim⟩
         have : IsTrans (Σ k, Ak k) sR := ⟨by
          rintro ⟨k1, a1⟩ ⟨k2, a2⟩ ⟨k3, a3⟩ h12 h23
          rcases h12 with h₁ | ⟨ek1, h₁⟩ <;> rcases h23 with h₂ | ⟨ek2, h₂⟩
          · exact Or.inl (h₁.trans h₂)
          · cases ek2; exact Or.inl h₁
          · cases ek1; exact Or.inl h₂
          · cases ek1; cases ek2; have := wK k1; exact Or.inr ⟨rfl, IsTrans.trans _ _ _ h₁ h₂⟩⟩
         have hwf_sR : WellFounded sR := ⟨fun ⟨k, a⟩ =>
          Nat.strongRecOn k (fun k ik a => ((wK k).wf.apply a).rec fun a _ ia =>
           ⟨_, fun ⟨m, b⟩ h => h.elim (fun l => ik m l b) fun ⟨e, h⟩ => by
            cases e; exact ia b h⟩) a⟩
         have : IsWellOrder (Σ k, Ak k) sR := { irrefl := fun ⟨k, a⟩ h => h.elim (Nat.lt_irrefl k) fun ⟨e, h⟩ => by cases e; have := wK k; exact irrefl a h, wf := hwf_sR }; obtain ⟨r, hw, he, tR⟩ := mH sR
          (fun p => ⟨p.2.1, dS ((Us p.1).2.1 p.2.2.1)⟩) fun ⟨m, a⟩ ⟨k, b⟩ h hs =>
           h.elim (fun l => a.2.2 ((h8 m k l b.1 b.2.1).trans hs)) fun ⟨e, h⟩ => by
            cases e; exact asymm h ((sP m).1 b a hs fun q => irrefl _ (q ▸ h))
         refine ⟨r, hw, he, (h0 ▸ bS ▸ ois fun k =>
          ((sT (Us k) k).choose_spec.2.1).trans ?_).trans tR⟩
         have := wK k; rw [← (sP k).2]
         exact (@RelEmbedding.ofMonotone (Ak k) (Σ m, Ak m) (rk k) sR _ _ (fun a => ⟨k, a⟩)
          fun _ _ h => Or.inr ⟨rfl, h⟩).ordinal_type_le
       · obtain ⟨r, hw, he, hg'⟩ := gG (dO ▸ h0 ▸ lt_add_of_pos_right a0 (bY g bH))
         have := hw; let u : D := enum r ⟨a0, hg'⟩
         let A := oY D u.1; let B := D \ A
         have aL : subwordOrdinal A < o := dL u.1 u.2
         obtain ⟨d, h5⟩ := exists_add_of_le ((by simp [u] : typein r u = a0) ▸ kM r he u)
         have h3 : d < ω ^ g := (cL a0).mp (h0 ▸ h5 ▸ aL); obtain ⟨rA, h9, g0, g1⟩ := ih _ aL A rfl
         have h4 : ∀ x ∈ A, ∀ y ∈ B, ¬ y <+ x := fun _ hx y hy s =>
          hx.2 ((dX fun n => hy.2 ⟨hy.1, n⟩).trans s)
         have g2 : subwordOrdinal B = ω ^ g := aS
          (fG fun gT => by
           obtain ⟨rB, h6, h7, hrB⟩ := gG gT; have hc := nG (fun _ h => h.1) h4
            rA h9 g0 rB h6 h7
           rw [dO, g1, h5, add_assoc, h0] at hc
           exact bJ hc ((cL a0).mpr ((add_omega0_opow h3).symm.trans_lt ((cL d).mpr hrB))))
          (fG fun lT => by
           have hu := oF A B; rw [union_sdiff_cancel (fun _ h => h.1), dO, h5, ← aB d h3, oN,
            aB _ (eD h3 lT), h0] at hu
           exact bJ hu ((cL a0).mpr (eD h3 lT)))
         obtain ⟨rB, h6, h7, htB⟩ := ih _ (by
          rw [g2, h0]
          exact (lt_add_of_pos_right (ω ^ g) (bY g bH)).trans_le
           (add_le_add_left (aG.resolve_left ha0) _)) B rfl
         have := h9; have := h6; obtain ⟨r', hw', he', tR⟩ := mH (Sum.Lex rA rB)
          (Sum.elim (fun x => ⟨x.1, dS x.2.1⟩) fun y => ⟨y.1, dS y.2.1⟩) fun _ _ h s => by
           cases h with
           | inl h => exact asymm h (g0 _ _ s fun e => irrefl _ (e ▸ h))
           | inr h => exact asymm h (h7 _ _ s fun e => irrefl _ (e ▸ h))
           | sep x y => exact h4 x.1 x.2 y.1 y.2 s
         exact ⟨r', hw', he', by
          rwa [type_sum_lex, g1, htB, h5, g2, add_assoc, add_omega0_opow h3, ← h0] at tR⟩
 exact hG _ L rfl

private abbrev oK := @subwordOrdinal_attained
private theorem nP {A : Type} [Finite A] {L D : Set (List A)}
    (hDL : D ⊆ L) (hlow : ∀ u ∈ D, ∀ v ∈ L \ D, ¬ v <+ u) :
    subwordOrdinal D + subwordOrdinal (L \ D) ≤ subwordOrdinal L := by
 obtain ⟨r1, w1, hext1, t1⟩ := oK D; obtain ⟨r2, w2, hext2, t2⟩ := oK (L \ D); rw [← t1, ← t2]
 exact nG hDL hlow r1 w1 hext1 r2 w2 hext2
private theorem qJ {A : Type} [Finite A] {L : Set (List A)}
    {x : List A} (hx : x ∈ L) :
    subwordOrdinal (oY L x) + 1 ≤ subwordOrdinal L := by
 have hS : oY L x ⊆ L := fun _ hy => hy.1
 have h0 : ∀ u ∈ oY L x, ∀ v ∈ L \ oY L x, ¬ v <+ u := by
  intro u hu v hv hvu; have hxv : x <+ v := by
   by_contra h; exact hv.2 ⟨hv.1, h⟩
  exact hu.2 (hxv.trans hvu)
 have h1 : (1 : Ordinal.{0}) ≤ subwordOrdinal (L \ oY L x) := by
  rw [← oH x]; exact oE fun y hy => by
   rw [cX] at hy; rw [hy]
   exact (⟨hx, fun h : x ∈ oY L x => h.2 (List.Sublist.refl x)⟩ : x ∈ L \ oY L x)
 exact le_trans ((add_le_add_iff_left _).mpr h1)
  (nP hS h0)
private theorem kW {A : Type} [Finite A] {L : Set (List A)}
    {x : List A} (hx : x ∈ L) :
    subwordOrdinal (oY L x) < subwordOrdinal L :=
  Order.add_one_le_iff.mp (qJ hx)
private theorem gD {A : Type} [Finite A] {L : Set (List A)}
    {b : Ordinal.{0}} (h : ∀ x ∈ L, subwordOrdinal (oY L x) < b) :
    subwordOrdinal L ≤ b := by
 rw [kF]; intro r hw eX; have : IsWellOrder L r := hw; apply qE
 intro u; exact lt_of_le_of_lt (kM r eX u) (h u.1 u.2)

theorem subwordOrdinal_eq_iSup_notAbove {α : Type} [Finite α] (L : Set (List α)) :
    subwordOrdinal L = ⨆ x : L, (subwordOrdinal (notAbove L x.1) + 1) := by
 apply aS
 · apply gD
   intro x hx
   exact fH (lt_add_one _)
    (oA (fun u : L => subwordOrdinal (oY L u.1) + 1) ⟨x, hx⟩)
 · exact ois fun x => qJ x.2

def langAppend {α : Type*} (L₁ L₂ : Set (List α)) : Set (List α) :=
  { w | ∃ u ∈ L₁, ∃ v ∈ L₂, u ++ v = w }
private abbrev oX := @langAppend
private theorem xJ {A : Type*} (L1 L2 : Set (List A))
    (u v : List A) :
    oY (oX L1 L2) (u ++ v) ⊆
      oX (oY L1 u) L2 ∪ oX L1 (oY L2 v) := by
 rintro w ⟨⟨u', hu', v', hv', rfl⟩, nT⟩; by_cases hu : u <+ u'
 · right
   exact ⟨u', hu', v', ⟨hv', fun hv => nT (hu.append hv)⟩, rfl⟩
 · left
   exact ⟨u', ⟨hu', hu⟩, v', hv', rfl⟩
private theorem xB {A : Type*} [Finite A] (S : Set (List A)) :
    ∃ ms : List (List A), (∀ m ∈ ms, m ∈ S) ∧ ∀ y ∈ S, ∃ m ∈ ms, m <+ y := by
 by_contra nT
 push Not at nT; have hT : ∀ ms : { l : List (List A) // ∀ m ∈ l, m ∈ S },
  ∃ y ∈ S, ∀ m ∈ ms.1, ¬ m <+ y := fun ms => nT ms.1 ms.2
 let seq : ℕ → { l : List (List A) // ∀ m ∈ l, m ∈ S } := fun k =>
  Nat.rec ⟨[], by simp⟩
   (fun _ prev =>
    let y := Classical.choose (hT prev)
    have hy := iD (hT prev)
    ⟨y :: prev.1, fun m hm => by
     rcases aE.mp hm with rfl | hm
     · exact hy.1
     · exact prev.2 m hm⟩) k
 let f : ℕ → List A := fun k => Classical.choose (hT (seq k))
 have hM : ∀ i j, i < j → f i ∈ (seq j).1 := by
  intro i j h0
  induction j with
  | zero => omega
  | succ j ih =>
    rcases fD (cH.mp h0) with rfl | lT
    · exact aC
    · exact aD _ (ih lT)
 obtain ⟨i, j, h0, hS⟩ := higman_sublist f; exact (iD (hT (seq j))).2 (f i) (hM i j h0) hS
private theorem kT {α : Type} [Finite α] (a : Ordinal) :
    ∀ (k : ℕ) (A : Set (List α)), subwordOrdinal A ≤ ω ^ a * k →
      ∃ Ss : List (Set (List α)), (∀ w ∈ A, ∃ S ∈ Ss, w ∈ S) ∧ ∀ S ∈ Ss, subwordOrdinal S ≤ ω ^ a
  | 0, A, hA => by
    rw [Nat.cast_zero, mul_zero, nonpos_iff_eq_zero, qN] at hA; exact hA ▸ ⟨[], by simp, by simp⟩
  | k + 1, A, hA => by
    let up (x : List α) := { y ∈ A | x <+ y }
    let A2 := { x ∈ A | subwordOrdinal (up x) ≤ ω ^ a }
    have hA1 : subwordOrdinal (A \ A2) ≤ ω ^ a * k :=
     gD fun x hx => by
      have gT : ω ^ a < subwordOrdinal (up x) := not_le.mp fun h => hx.2 ⟨hx.1, h⟩
      have eQ : A \ oY A x = up x := ext fun y =>
       ⟨fun ⟨hy, hn⟩ => ⟨hy, Classical.not_not.mp fun h => hn ⟨hy, h⟩⟩, fun ⟨hy, h⟩ =>
         ⟨hy, (·.2 h)⟩⟩
      have h0 : subwordOrdinal (oY A x) + subwordOrdinal (up x) ≤ ω ^ a * k + ω ^ a :=
       by have h1 := nP (L := A) (D :=
           oY A x) (fun _ h => h.1) fun _ hu _ hv hvu => hu.2 ((Classical.not_not.mp fun h =>
            hv.2 ⟨hv.1, h⟩).trans hvu)
          rw [eQ] at h1; exact h1.trans (by simpa [Nat.cast_succ, _root_.mul_add_one] using hA)
      exact (oE (L₁ := oY (A \ A2) x) (L₂ := oY A x) fun _ h => ⟨h.1.1, h.2⟩).trans_lt (fB fun gE =>
       bJ ((_root_.add_le_add gE le_rfl).trans h0) ((cL (ω ^ a * (k : Ordinal))).mpr gT))
    obtain ⟨Ss, hc, hb⟩ := kT a k (A \ A2) hA1; obtain ⟨ms, hms, h3⟩ := xB A2
    exact ⟨Ss ++ ms.map up, fun w hw => by
     by_cases h2 : w ∈ A2
     · obtain ⟨m, hm, hmw⟩ := h3 w h2; exact ⟨_, iV _ (cU hm), hw, hmw⟩
     · obtain ⟨S, hS, hwS⟩ := hc w ⟨hw, h2⟩; exact ⟨S, jG _ hS, hwS⟩,
     fun S hS => (aP.mp hS).elim (hb S) fun h => by
      obtain ⟨m, hm, rfl⟩ := aF.mp h; exact (hms m hm).2⟩
private theorem qG {α : Type} [Finite α] {a : Ordinal.{0}} (ha : a ≠ 0)
    {A : Set (List α)} (hA : subwordOrdinal A < ω ^ a) :
    ∃ a1 < a, ∃ Ss : List (Set (List α)), (∀ w ∈ A, ∃ S ∈ Ss, w ∈ S) ∧
      ∀ S ∈ Ss, subwordOrdinal S ≤ ω ^ a1 := by
 obtain ⟨a1, ha1, k, hk⟩ := (oD ha).mp hA; obtain ⟨Ss, hE, bD⟩ := kT a1 k A (le_of_lt hk)
 exact ⟨a1, ha1, Ss, hE, bD⟩

theorem subwordOrdinal_langAppend_le_omega0_opow {α : Type} [Finite α]
    {L1 L2 : Set (List α)} {a b : Ordinal}
    (h1 : subwordOrdinal L1 ≤ ω ^ a) (h2 : subwordOrdinal L2 ≤ ω ^ b) :
    subwordOrdinal (langAppend L1 L2) ≤ ω ^ ordNAdd a b := by
 suffices hm : ∀ s a b, ordNAdd a b = s → ∀ L1 L2 : Set (List α),
  subwordOrdinal L1 ≤ ω ^ a → subwordOrdinal L2 ≤ ω ^ b → subwordOrdinal (oX L1 L2) ≤ ω ^ s from
  hm _ a b rfl L1 L2 h1 h2
 intro s; refine Ordinal.lt_wf.induction (motive :=
   fun s =>
    ∀ a b, ordNAdd a b = s → ∀ L1 L2 : Set (List α),
     subwordOrdinal L1 ≤ ω ^ a → subwordOrdinal L2 ≤ ω ^ b →
      subwordOrdinal (oX L1 L2) ≤ ω ^ s) s fun s ih a b hs L1 L2 h1 h2 => ?_
 have hL : ∀ x y, ordNAdd x y = s → ∀ A B : Set (List α),
  subwordOrdinal A < ω ^ x → subwordOrdinal B ≤ ω ^ y → subwordOrdinal (oX A B) < ω ^ s := by
  intro x y hxy A B hA hB; rcases eq_or_ne x 0 with rfl | x0
  · simp only [opow_zero, Order.lt_one_iff, qN] at hA; subst hA
    rw [show oX (∅ : Set (List α)) B = ∅ by ext; simp [oX, langAppend], subwordOrdinal_empty]
    exact bY s bH
  · obtain ⟨x1, hx1, k, hk⟩ := (oD x0).mp hA; obtain ⟨Ss, hc, hb⟩ := kT x1 k A hk.le
    have hs' : ordNAdd x1 y < s := hxy ▸ gQ hx1 y
    have hl : gY (Ss.map fun S => subwordOrdinal (oX S B)) ≤
     ω ^ ordNAdd x1 y * Ss.length := by
     rw [← zD]; clear hc; induction Ss with
     | nil => simp [gY]
     | cons S tl it => exact uQ (ih _ hs' x1 y rfl S B (hb S aC) hB) (it fun T m => hb T (aD _ m))
    exact ((oE (L₁ := oX A B) (L₂ :=
      ⋃ S ∈ Ss, oX S B) fun _ ⟨u, hu, v, hv, e⟩ => let ⟨S, hS, huS⟩ := hc u hu
     bZ.mpr ⟨S, hS, u, huS, v, hv, e⟩).trans
     ((tT Ss _).trans hl)).trans_lt (oB (lB _) hs')
 refine gD fun _ ⟨u, hu, v, hv, e⟩ => e ▸ ?_
 have hr (S : Set (List α)) : subwordOrdinal (reverse '' S) = subwordOrdinal S :=
  (kV (Equiv.Set.image reverse S reverse_injective) fun _ _ => reverse_sublist.symm).symm
 have hre : reverse '' oX L1 (oY L2 v) = oX (reverse '' oY L2 v) (reverse '' L1) :=
  ext fun _ => ⟨fun ⟨_, ⟨x, hx, y, hy, e⟩, r⟩ =>
    ⟨_, ⟨y, hy, rfl⟩, _, ⟨x, hx, rfl⟩, r ▸ e ▸ reverse_append.symm⟩,
   fun ⟨_, ⟨y, hy, rfl⟩, _, ⟨x, hx, rfl⟩, r⟩ => ⟨x ++ y, ⟨x, hx, y, hy, rfl⟩, r ▸ reverse_append⟩⟩
 exact ((oE (xJ L1 L2 u v)).trans (oF _ _)).trans_lt (eD (hL a b hs _ L2 ((kW hu).trans_le h1) h2)
   (by rw [← hr, hre]; exact hL b a (oP b a ▸ hs) _ _
        (((hr _).trans_lt (kW hv)).trans_le h2) ((hr L1).trans_le h1)))
private abbrev sLA := @subwordOrdinal_langAppend_le_omega0_opow
private theorem qV {A : Type} [Finite A] {L1 L2 : Set (List A)}
    (r : Ordinal) (h1 : subwordOrdinal L1 < ω ^ (ω ^ r)) (h2 : subwordOrdinal L2 < ω ^ (ω ^ r)) :
    subwordOrdinal (oX L1 L2) < ω ^ (ω ^ r) := by
 obtain ⟨a, ha, S1, c1, b1⟩ := qG (lV r lC) h1; obtain ⟨b, hb, S2, c2, b2⟩ := qG (lV r lC) h2
 let ps := S1.flatMap fun X => S2.map (X, ·)
 refine ((oE (L₁ := oX L1 L2) (L₂ := ⋃ p ∈ ps, oX p.1 p.2) fun _ ⟨u, hu, v, hv, e⟩ =>
  let ⟨X, mX, uX⟩ := c1 u hu; let ⟨Y, mY, vY⟩ := c2 v hv
  bZ.mpr ⟨(X, Y), aQ.mpr ⟨X, mX, cU mY⟩, u, uX, v, vY, e⟩).trans
  (tT ps _)).trans_lt (tH fun _ m => ?_)
 obtain ⟨_, hp, rfl⟩ := aF.mp m; obtain ⟨X, mX, hm⟩ := aQ.mp hp; obtain ⟨Y, mY, rfl⟩ := aF.mp hm
 exact (sLA (b1 X mX) (b2 Y mY)).trans_lt
  ((cG aX).mpr (eD ha hb))

def downClosure {α : Type*} (L : Set (List α)) : Set (List α) :=
  { u | ∃ v ∈ L, u <+ v }

theorem subwordOrdinal_above_eq {α : Type} [Finite α] {L : Set (List α)} {e : Ordinal}
    (ho : subwordOrdinal L = ω ^ e) {w : List α} (hw : w ∈ downClosure L) :
    subwordOrdinal { v ∈ L | w <+ v } = ω ^ e := by
 obtain ⟨x, hx, wx⟩ := hw; refine aS (ho ▸ oE fun _ h => h.1) (fG fun h =>
  by
   classical
   exact bJ (ho ▸ (oE fun v hv =>
     if s : x <+ v then Or.inr ⟨hv, wx.trans s⟩ else Or.inl ⟨hv, s⟩).trans
   (oF ..)) (eD (ho ▸ kW hx) h))

def toFinLang (n : ℕ) (L : Set (List ℕ)) : Set (List (Fin n)) :=
  { u | u.map Fin.val ∈ L }

def BddAlpha (L : Set (List ℕ)) : Prop := ∃ n : ℕ, ∀ w ∈ L, ∀ a ∈ w, a < n
private abbrev oZ := BddAlpha
private def gX (n : ℕ) : ∀ (w : List ℕ), (∀ a ∈ w, a < n) →
    { u : List (Fin n) // u.map Fin.val = w }
  | [], _ => ⟨[], rfl⟩
  | a :: w, hw =>
    let ⟨u, hu⟩ := gX n w fun b hb => hw b (aD _ hb)
    ⟨⟨a, hw a mem_cons_self⟩ :: u, by simp [hu]⟩

theorem subwordOrdinal_eq_toFinLang {n : ℕ} {L : Set (List ℕ)}
    (hL : ∀ w ∈ L, ∀ a ∈ w, a < n) :
    subwordOrdinal L = subwordOrdinal (toFinLang n L) := by
 let f : L → toFinLang n L := fun w =>
  ⟨(gX n w.1 (hL w.1 w.2)).1, by
   change (gX n w.1 (hL w.1 w.2)).1.map Fin.val ∈ L; rw [(gX n w.1 (hL w.1 w.2)).2]; exact w.2⟩
 let g : toFinLang n L → L := fun u => ⟨u.1.map Fin.val, u.2⟩
 have h0 : ∀ u v : List (Fin n), u <+ v ↔ u.map Fin.val <+ v.map Fin.val := by
  intro u v; refine ⟨fun h => h.map Fin.val, fun h => ?_⟩
  obtain ⟨z, hz, eQ⟩ := iZ.mp h; exact (dU.mpr iG eQ) ▸ hz
 let e : L ≃ toFinLang n L :=
  { toFun := f
    invFun := g
    left_inv := fun w => bQ (gX n w.1 (hL w.1 w.2)).2
    right_inv := fun u => bQ (dU.mpr iG (gX n (u.1.map Fin.val) (hL _ u.2)).2) }
 have he : ∀ w1 w2 : L, w1.1 <+ w2.1 ↔ (e w1).1 <+ (e w2).1 := fun w1 w2 => by
  rw [h0]; change w1.1 <+ w2.1 ↔ (e.symm (e w1)).1 <+ (e.symm (e w2)).1
  rw [e.symm_apply_apply, e.symm_apply_apply]
 have h2 : subwordTypeSet L = subwordTypeSet (toFinLang n L) := by
  ext o; constructor
  · rintro ⟨r, hw, eX, rfl⟩
    let r' : toFinLang n L → toFinLang n L → Prop := fun x y => r (e.symm x) (e.symm y)
    let h1 : r ≃r r' :=
     { toEquiv := e
       map_rel_iff' := by
        intro a b; change r (e.symm (e a)) (e.symm (e b)) ↔ r a b; simp }
    have hw' : IsWellOrder (toFinLang n L) r' := h1.symm.toRelEmbedding.isWellOrder
    refine ⟨r', hw', fun x y h3 nE => eX _ _ ((he _ _).mpr (by simpa using h3))
     fun h => nE (by simpa using congrArg e h), Ordinal.type_eq.mpr ⟨h1⟩⟩
  · rintro ⟨r', hw', hext', rfl⟩
    let r : L → L → Prop := fun x y => r' (e x) (e y)
    let h1 : r ≃r r' := { toEquiv := e, map_rel_iff' := Iff.rfl }
    have hw : IsWellOrder L r := h1.toRelEmbedding.isWellOrder
    refine ⟨r, hw, fun x y h3 nE => hext' _ _ ((he x y).mp h3)
     fun h => nE (e.injective h), (jZ.mpr ⟨h1⟩).symm⟩
 simp only [subwordOrdinal, h2]
private abbrev oG := @subwordOrdinal_eq_toFinLang
private theorem qP {n : ℕ} {u v : List (Fin n)} :
    u.map Fin.val <+ v.map Fin.val ↔ u <+ v := by
 refine ⟨fun h => ?_, fun h => h.map Fin.val⟩
 obtain ⟨z, hz, eQ⟩ := iZ.mp h; exact (dU.mpr iG eQ) ▸ hz
private theorem gF : subwordOrdinal (∅ : Set (List ℕ)) = 0 := by
 rw [subwordOrdinal_eq_toFinLang (n := 0) (by simp)]; have : toFinLang 0 ∅ = ∅ := rfl; rw [this, oJ]
private theorem gV (w : List ℕ) :
    subwordOrdinal ({w} : Set (List ℕ)) = 1 := by
 let n := w.foldl max 0 + 1
 have hw : ∀ a ∈ w, a < n := by
  intro a ha; have : ∀ (xs : List ℕ) (init : ℕ), a ∈ xs → a ≤ xs.foldl max init := by
   intro xs; induction xs with
   | nil => simp
   | cons x xs ih =>
     intro init hm; rcases aE.mp hm with rfl | hm
     · have mO : ∀ (zs : List ℕ) (m : ℕ), m ≤ zs.foldl max m := by
        intro zs; induction zs with
        | nil => intro m; exact le_rfl
        | cons y ys ihy => intro m; exact le_trans (iY m y) (ihy (max m y))
       exact le_trans (dH init a) (mO xs (max init a))
     · exact ih _ hm
  exact fY (this w 0 ha)
 rw [oG (n := n) (fun u hu => by rw [cX.mp hu]; exact hw)]
 have eQ : toFinLang n {w} = {(gX n w hw).1} := by
  ext u; simp only [toFinLang, cX]
  exact ⟨fun h => dU.mpr iG (h.trans (gX n w hw).2.symm), fun h => h ▸ (gX n w hw).2⟩
 rw [eQ, oH]
private theorem gA {L1 L2 : Set (List ℕ)} (h : L1 ⊆ L2) (hb : oZ L2) :
    subwordOrdinal L1 ≤ subwordOrdinal L2 := by
 obtain ⟨n, hn⟩ := hb; rw [oG (fun w hw => hn w (h hw)), oG hn]
 exact oE fun u hu => h hu
private theorem kA {L1 L2 : Set (List ℕ)} (h1 : oZ L1) (h2 : oZ L2) :
    subwordOrdinal (L1 ∪ L2) ≤ ordNAdd (subwordOrdinal L1) (subwordOrdinal L2) := by
 obtain ⟨n1, g1⟩ := h1; obtain ⟨n2, g2⟩ := h2
 have b1 w (h : w ∈ L1) a m := (g1 w h a m).trans_le (iY n1 n2)
 have b2 w (h : w ∈ L2) a m := (g2 w h a m).trans_le (dH n1 n2)
 rw [oG fun w h => h.elim (b1 w) (b2 w), oG b1, oG b2]
 exact oF ..
private theorem nU {B : Type} (xs : List B) (F : B → Set (List ℕ))
    (hF : ∀ x ∈ xs, oZ (F x)) :
    subwordOrdinal (⋃ x ∈ xs, F x) ≤ gY (xs.map fun x => subwordOrdinal (F x)) := by
 induction xs with
 | nil => simp [gY, gF]
 | cons x xs ih =>
   have eQ : (⋃ y ∈ x :: xs, F y) = F x ∪ ⋃ y ∈ xs, F y := by ext w; simp
   have h0 : oZ (⋃ y ∈ xs, F y) := by
    have : ∀ (ys : List B), (∀ y ∈ ys, oZ (F y)) → oZ (⋃ y ∈ ys, F y) := by
     intro ys; induction ys with
     | nil => exact fun _ => ⟨0, by simp⟩
     | cons y ys ihy =>
       intro hy; obtain ⟨n1, hn1⟩ := hy y aC; obtain ⟨n2, hn2⟩ := ihy fun z hz => hy z (aD _ hz)
       refine ⟨max n1 n2, fun w hw a ha => ?_⟩
       simp only [aE, iUnion_iUnion_eq_or_left, mem_union] at hw
       exact hw.elim (fun h => fH (hn1 w h a ha) (iY _ _))
        (fun h => fH (hn2 w h a ha) (dH _ _))
    exact this xs fun y hy => hF y (aD _ hy)
   rw [eQ]
   exact le_trans (kA (hF x aC) h0)
    (gU _ (ih fun y hy => hF y (aD _ hy)))
private theorem qC {L1 L2 : Set (List ℕ)} (h1 : oZ L1) (h2 : oZ L2) :
    oZ (oX L1 L2) := by
 obtain ⟨n1, hn1⟩ := h1; obtain ⟨n2, hn2⟩ := h2; refine ⟨max n1 n2, ?_⟩
 rintro _ ⟨u, hu, v, hv, rfl⟩ a ha
 rcases aP.mp ha with ha | ha
 · exact fH (hn1 u hu a ha) (iY _ _)
 · exact fH (hn2 v hv a ha) (dH _ _)
private theorem wD (n : ℕ) {L1 L2 : Set (List ℕ)} :
    toFinLang n (oX L1 L2) = oX (toFinLang n L1) (toFinLang n L2) := by
 ext w; simp only [toFinLang, langAppend]; constructor
 · rintro ⟨u, hu, v, hv, eQ⟩; have hL : u.length ≤ w.length := by
    have := congrArg length eQ; simp at this; omega
   refine ⟨w.take u.length, ?_, w.drop u.length, ?_, fJ _ _⟩
   · have htk : (w.take u.length).map Fin.val = u := by
      rw [map_take, ← eQ, take_left]
     change (w.take u.length).map Fin.val ∈ L1; rwa [htk]
   · have hdp : (w.drop u.length).map Fin.val = v := by
      rw [map_drop, ← eQ, drop_left]
     change (w.drop u.length).map Fin.val ∈ L2; rwa [hdp]
 · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨u.map Fin.val, hu, v.map Fin.val, hv, map_append.symm⟩
private theorem mM {L1 L2 : Set (List ℕ)} {a b : Ordinal}
    (hb1 : oZ L1) (hb2 : oZ L2) (h1 : subwordOrdinal L1 ≤ ω ^ a) (h2 : subwordOrdinal L2 ≤ ω ^ b) :
    subwordOrdinal (oX L1 L2) ≤ ω ^ ordNAdd a b := by
 obtain ⟨n1, g1⟩ := hb1; obtain ⟨n2, g2⟩ := hb2
 have b1 w (h : w ∈ L1) c m := (g1 w h c m).trans_le (iY n1 n2)
 have b2 w (h : w ∈ L2) c m := (g2 w h c m).trans_le (dH n1 n2)
 rw [oG (L :=
   langAppend L1 L2) fun _ ⟨u, hu, v, hv, e⟩ c m => (aP.mp (e ▸ m)).elim (b1 u hu c) (b2 v hv c),
  wD]
 exact sLA (oG b1 ▸ h1) (oG b2 ▸ h2)
private theorem qQ {L1 L2 : Set (List ℕ)} (r : Ordinal)
    (hb1 : oZ L1) (hb2 : oZ L2) (h1 : subwordOrdinal L1 < ω ^ (ω ^ r)) (h2 : subwordOrdinal L2 < ω ^
      (ω ^ r)) :
    subwordOrdinal (oX L1 L2) < ω ^ (ω ^ r) := by
 obtain ⟨n1, g1⟩ := hb1; obtain ⟨n2, g2⟩ := hb2
 have b1 w (h : w ∈ L1) c m := (g1 w h c m).trans_le (iY n1 n2)
 have b2 w (h : w ∈ L2) c m := (g2 w h c m).trans_le (dH n1 n2)
 rw [oG (L :=
   langAppend L1 L2) fun _ ⟨u, hu, v, hv, e⟩ c m => (aP.mp (e ▸ m)).elim (b1 u hu c) (b2 v hv c),
  wD]
 exact qV r (oG b1 ▸ h1) (oG b2 ▸ h2)
private theorem gZ {L : Set (List ℕ)} (hb : oZ L)
    {b : Ordinal.{0}} (h : ∀ x ∈ L, subwordOrdinal (oY L x) < b) :
    subwordOrdinal L ≤ b := by
 obtain ⟨n, hn⟩ := hb; rw [oG hn]; apply gD
 intro u hu; have nA : ∀ w ∈ oY L (u.map Fin.val), ∀ c ∈ w, c < n := fun w hw => hn w hw.1
 have eQ : oY (toFinLang n L) u = toFinLang n (oY L (u.map Fin.val)) := by
  ext v; simp [notAbove, toFinLang, qP]
 rw [eQ, ← oG nA]; exact h (u.map Fin.val) hu
private theorem nJ {L : Set (List ℕ)} (hb : oZ L)
    {x : List ℕ} (hx : x ∈ L) : subwordOrdinal (oY L x) < subwordOrdinal L := by
 obtain ⟨n, hn⟩ := hb; have nA : ∀ w ∈ oY L x, ∀ c ∈ w, c < n := fun w hw => hn w hw.1
 let ux := (gX n x (hn x hx)).1
 have h0 : ux.map Fin.val = x := (gX n x (hn x hx)).2
 have eQ : toFinLang n (oY L x) = oY (toFinLang n L) ux := by
  ext v; simp [toFinLang, notAbove, ← h0, qP]
 rw [oG nA, oG hn, eQ]; exact kW (show ux ∈ toFinLang n L by simp [toFinLang, h0, hx])
private theorem mP {L : Set (List ℕ)} (hb : oZ L)
    (o : Ordinal.{0}) (f : o.ToType → List ℕ) (hM : ∀ x, f x ∈ L)
    (aN : ∀ x y : o.ToType, x < y → ¬ f y <+ f x) :
    o ≤ subwordOrdinal L := by
 obtain ⟨n, hn⟩ := hb; rw [oG hn]
 refine nC o
  (fun x => (gX n (f x) (hn _ (hM x))).1)
  (fun x => by simp [toFinLang, (gX n (f x) (hn _ (hM x))).2, hM x])
  fun x y hxy hS => aN x y hxy ?_
 have := hS.map Fin.val; rwa [(gX n (f y) (hn _ (hM y))).2, (gX n (f x) (hn _ (hM x))).2] at this
private theorem qK {L D : Set (List ℕ)} (hb : oZ L)
    (hDL : D ⊆ L) (hlow : ∀ u ∈ D, ∀ v ∈ L \ D, ¬ v <+ u) :
    subwordOrdinal D + subwordOrdinal (L \ D) ≤ subwordOrdinal L := by
 obtain ⟨n, hn⟩ := hb; rw [oG (fun w hw => hn w (hDL hw)), oG (fun w hw => hn w hw.1), oG hn]
 have h0 : toFinLang n (L \ D) = toFinLang n L \ toFinLang n D := rfl; rw [h0]
 exact nP (fun _ hu => hDL hu) fun u hu v hv hS =>
  hlow _ hu _ hv (hS.map Fin.val)
private theorem tA {L : Set (List ℕ)} (hb : oZ L) {e : Ordinal.{0}}
    (ho : subwordOrdinal L = ω ^ e) {w : List ℕ} (hw : w ∈ downClosure L) :
    subwordOrdinal { v ∈ L | w <+ v } = ω ^ e := by
 obtain ⟨n, hn⟩ := hb; have wN : ∀ a ∈ w, a < n := by
  obtain ⟨v, hv, h1⟩ := hw; exact fun a ha => hn v hv a (h1.subset ha)
 let uw := (gX n w wN).1
 have h2 : uw.map Fin.val = w := (gX n w wN).2; have h0 : uw ∈ downClosure (toFinLang n L) := by
  obtain ⟨v, hv, h1⟩ := hw
  refine ⟨(gX n v (hn v hv)).1, by simp [toFinLang, (gX n v (hn v hv)).2, hv], ?_⟩
  rw [← qP, h2, (gX n v (hn v hv)).2]; exact h1
 rw [oG (fun v hv => hn v hv.1)]
 have eQ : toFinLang n { v ∈ L | w <+ v } = { u ∈ toFinLang n L | uw <+ u } := by
  ext u; simp [toFinLang, ← h2, qP]
 rw [eQ]; exact subwordOrdinal_above_eq (oG hn ▸ ho) h0

/-! ## Section 3. Automaton SCCs, Letter-Deletion Rank, and Bitmask DP (Theorem 2) -/

abbrev TransList : Type := List (ℕ × ℕ × ℕ)
private abbrev TL := TransList

abbrev FinNFACode : Type := ℕ × ℕ × TransList × List ℕ × List ℕ
private abbrev NC := FinNFACode

abbrev FinDFACode : Type := ℕ × ℕ × List ((ℕ × ℕ) × ℕ) × ℕ × List ℕ
private abbrev DC := FinDFACode

inductive RunIn (trans : TransList) (C : List ℕ) : ℕ → List ℕ → ℕ → Prop
  | nil {p : ℕ} (hp : p ∈ C) : RunIn trans C p [] p
  | cons {p a s r : ℕ} {w : List ℕ} (hp : p ∈ C) (he : (p, a, s) ∈ trans)
      (hrest : RunIn trans C s w r) : RunIn trans C p (a :: w) r
private theorem RunIn.start_mem {trans : TL} {C : List ℕ} {p r : ℕ} {w : List ℕ}
    (h : RunIn trans C p w r) : p ∈ C := by
 cases h with
 | nil hp => exact hp
 | cons hp _ _ => exact hp
private theorem RunIn.end_mem {trans : TL} {C : List ℕ} {p r : ℕ} {w : List ℕ}
    (h : RunIn trans C p w r) : r ∈ C := by
 induction h with
 | nil hp => exact hp
 | cons _ _ _ ih => exact ih
private theorem RunIn.append {trans : TL} {C : List ℕ} {p s r : ℕ} {u v : List ℕ}
    (h1 : RunIn trans C p u s) (h2 : RunIn trans C s v r) :
    RunIn trans C p (u ++ v) r := by
 induction h1 with
 | nil _ => exact h2
 | cons hp he _ ih => exact RunIn.cons hp he (ih h2)
private theorem RunIn.mono {trans1 trans2 : TL} {C1 C2 : List ℕ} {p r : ℕ} {w : List ℕ}
    (ht : ∀ e ∈ trans1, e ∈ trans2) (hC : ∀ x ∈ C1, x ∈ C2)
    (h : RunIn trans1 C1 p w r) : RunIn trans2 C2 p w r := by
 induction h with
 | nil hp => exact RunIn.nil (hC _ hp)
 | cons hp he _ ih => exact RunIn.cons (hC _ hp) (ht _ he) ih
private theorem RunIn.split_append {trans : TL} {C : List ℕ} {p r : ℕ} {u v : List ℕ}
    (h : RunIn trans C p (u ++ v) r) :
    ∃ s ∈ C, RunIn trans C p u s ∧ RunIn trans C s v r := by
 induction u generalizing p with
 | nil => exact ⟨p, h.start_mem, RunIn.nil h.start_mem, h⟩
 | cons a u ih =>
   cases h with
   | cons hp he hR =>
     obtain ⟨s, hs, h1, h2⟩ := ih hR; exact ⟨s, hs, RunIn.cons hp he h1, h2⟩
private theorem RunIn.wordPow {trans : TL} {C : List ℕ} {s : ℕ} {z : List ℕ}
    (hs : s ∈ C) (hz : RunIn trans C s z s) :
    ∀ k : ℕ, RunIn trans C s (sZ z k) s
  | 0 => RunIn.nil hs
  | k + 1 => hz.append (RunIn.wordPow hs hz k)
private theorem RunIn.sepJoin {trans : TL} {C : List ℕ} {s : ℕ} {Z : List ℕ}
    (hZ : RunIn trans C s Z s) :
    ∀ {ws : List (List ℕ)}, (∀ w ∈ ws, RunIn trans C s w s) →
      RunIn trans C s (mE Z ws) s
  | [], _ => hZ
  | w :: _, hws =>
    (hZ.append (hws w aC)).append
     (RunIn.sepJoin hZ fun u hu => hws u (aD _ hu))

def sccLang (trans : TransList) (C : List ℕ) (p r : ℕ) : Set (List ℕ) :=
  { w | RunIn trans C p w r }

def nfaLang : FinNFACode → Set (List ℕ)
  | (n, q, tr, init, acc) =>
    let t := tr.filter fun e => Nat.blt e.1 q && Nat.blt e.2.1 n && Nat.blt e.2.2 q
    { w | ∃ p ∈ init, ∃ r ∈ acc, RunIn t (List.range q) p w r }

def dropLetter (trans : TransList) (a : ℕ) : TransList := trans.filter fun e => !Nat.beq e.2.1 a
private abbrev oV := dropLetter

def maskTrans (trans : TransList) (mask : ℕ) : TransList := trans.filter fun e => mask.testBit e.2.1

def natMem (x : ℕ) (l : List ℕ) : Bool := l.any (fun y => Nat.beq y x)
private theorem eH {x : ℕ} {l : List ℕ} : natMem x l = true ↔ x ∈ l := by
 simp only [natMem, List.any_eq_true, bF]
 exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

def reachStep (trans : TransList) (C front : List ℕ) : List ℕ := C.filter fun v =>
    natMem v front ||
    trans.any (fun e => natMem e.1 front && natMem e.2.2 C && Nat.beq e.2.2 v)

def reachIn (fuel : ℕ) (trans : TransList) (C : List ℕ) (s : ℕ) : List ℕ :=
  Nat.rec (if natMem s C then [s] else []) (fun _ cur => reachStep trans C cur) fuel
private theorem xR {trans : TL} {C front : List ℕ} {v : ℕ} :
    v ∈ reachStep trans C front ↔
      v ∈ C ∧ (v ∈ front ∨ ∃ p ∈ front, ∃ a, (p, a, v) ∈ trans) := by
 simp only [reachStep, aA, Bool.or_eq_true, eH, List.any_eq_true, aY, bF]; constructor
 · rintro ⟨h0, h | ⟨⟨p, a, r⟩, he, ⟨hp, _⟩, rfl⟩⟩
   · exact ⟨h0, Or.inl h⟩
   · exact ⟨h0, Or.inr ⟨p, hp, a, he⟩⟩
 · rintro ⟨h0, h | ⟨p, hp, a, he⟩⟩
   · exact ⟨h0, Or.inl h⟩
   · exact ⟨h0, Or.inr ⟨(p, a, v), he, ⟨hp, h0⟩, rfl⟩⟩
private theorem uZ :
    ∀ (fl : ℕ) {trans : TL} {C : List ℕ} {s v : ℕ},
      v ∈ reachIn fl trans C s → ∃ w, RunIn trans C s w v
  | 0, _, C, s, v, hv => by
    simp only [reachIn] at hv
    split_ifs at hv with hs
    · rcases bC.mp hv with rfl
      exact ⟨[], RunIn.nil (eH.mp hs)⟩
    · exact (bK hv).elim
  | k + 1, tr, C, s, v, hv => by
    change v ∈ reachStep tr C (reachIn k tr C s) at hv
    obtain ⟨hvC, h | ⟨p, hp, a, he⟩⟩ := xR.mp hv
    · exact uZ k h
    · obtain ⟨w, hw⟩ := uZ k hp
      exact ⟨w ++ [a], hw.append (RunIn.cons hw.end_mem he (RunIn.nil hvC))⟩
private theorem yE :
    ∀ {trans : TL} {C : List ℕ} {s v : ℕ} {w : List ℕ} {fl : ℕ},
      RunIn trans C s w v → w.length ≤ fl → v ∈ reachIn fl trans C s := by
 intro trans C s v w fl h hL
 induction fl generalizing v w with
 | zero =>
   have hw0 : w = [] := dD (Nat.le_zero.mp hL); subst hw0
   cases h with
   | nil hs => simp [reachIn, eH.mpr hs]
 | succ k ih =>
   change v ∈ reachStep trans C (reachIn k trans C s); rw [xR]; refine ⟨h.end_mem, ?_⟩
   rcases w.eq_nil_or_concat with rfl | ⟨u, a, rfl⟩
   · cases h with
     | nil hs =>
       left
       exact ih (RunIn.nil hs) (bX k)
   · rw [concat_eq_append] at h hL; obtain ⟨p, _, h1, h2⟩ := h.split_append
     cases h2 with
     | cons _ he nL =>
       cases nL with
       | nil _ =>
         right
         exact ⟨p, ih h1 (by simp at hL; omega), a, he⟩
private theorem RunIn.exists_short {trans : TL} {C : List ℕ} (nD : C.Nodup)
    {p r : ℕ} {w : List ℕ} (h : RunIn trans C p w r) :
    ∃ w', w'.length ≤ C.length ∧ RunIn trans C p w' r := by
 have hX : ∀ (m : ℕ) (u : List ℕ) (s t : ℕ), u.length = m → RunIn trans C s u t →
  ∃ w', w'.length ≤ C.length ∧ RunIn trans C s w' t := fun m =>
  Nat.strong_induction_on m fun m h3 u s t hL hU => by
   rcases le_or_gt m C.length with lE | gT
   · exact ⟨u, hL ▸ lE, hU⟩
   · let prefState : ∀ (k : ℕ), k ≤ m → { q1 : ℕ // q1 ∈ C ∧
     ∃ u1 u2, u = u1 ++ u2 ∧ u1.length = k ∧
      RunIn trans C s u1 q1 ∧ RunIn trans C q1 u2 t } := by
      intro k hk; have hex : ∃ q1 ∈ C, ∃ u1 u2, u = u1 ++ u2 ∧ u1.length = k ∧
        RunIn trans C s u1 q1 ∧ RunIn trans C q1 u2 t := by
        subst hL; clear gT h3; induction k generalizing u s with
        | zero => exact ⟨s, hU.start_mem, [], u, rfl, rfl, .nil hU.start_mem, hU⟩
        | succ k ihk =>
          cases hU with
          | nil => simp at hk
          | cons hs he r1 =>
            obtain ⟨q1, hq1, u1, u2, rfl, hkl, hA, hB⟩ := ihk _ _ r1 (by simp at hk; omega)
            exact ⟨q1, hq1, _ :: u1, u2, rfl, by simp [hkl], .cons hs he hA, hB⟩
      exact ⟨Classical.choose hex, iD hex⟩
     let f : Fin (m + 1) → Finset.mk C.toFinset.val C.toFinset.nodup :=
      fun i => ⟨(prefState i.1 (cH.mp i.2)).1, dE.mpr (prefState i.1 (cH.mp i.2)).2.1⟩
     have cD : dN C.toFinset < dN (Fin (m + 1)) := by
      dsimp only [dN]; rw [Fintype.card_coe, Fintype.card_fin, fT nD]; omega
     obtain ⟨i, j, hij, eQ⟩ := Fintype.exists_ne_map_eq_of_card_lt f cD
     wlog lT : i.1 < j.1 generalizing i j
     · exact this j i hij.symm eQ.symm (by omega)
     have h2 : (prefState i.1 (cH.mp i.2)).1 =
      (prefState j.1 (cH.mp j.2)).1 := aH Subtype.val eQ
     obtain ⟨_, u1, _, hu1, l1, hA1, _⟩ := (prefState i.1 (cH.mp i.2)).2
     obtain ⟨_, _, v2, hv2, l2, _, hB2⟩ := (prefState j.1 (cH.mp j.2)).2
     have h0 : v2.length = m - j.1 := by
      have := congrArg length hv2; simp [l2, hL] at this; omega
     have h1 : (u1 ++ v2).length < m := by simp [l1, h0]; omega
     exact h3 (u1 ++ v2).length h1 (u1 ++ v2) s t rfl (hA1.append (h2 ▸ hB2))
 exact hX w.length w p r rfl h
private theorem uD {fl : ℕ} {trans : TL} {C : List ℕ} (nD : C.Nodup)
    (hfuel : C.length ≤ fl) {s v : ℕ} :
    v ∈ reachIn fl trans C s ↔ ∃ w, RunIn trans C s w v := by
 refine ⟨uZ fl, ?_⟩
 rintro ⟨w, hw⟩; obtain ⟨w', hL, hw'⟩ := hw.exists_short nD; exact yE hw' (le_trans hL hfuel)

def sccIn (fuel : ℕ) (trans : TransList) (C : List ℕ) (s : ℕ) : List ℕ :=
  C.filter fun u => natMem u (reachIn fuel trans C s) && natMem s (reachIn fuel trans C u)
private theorem mZ {fl : ℕ} {trans : TL} {C : List ℕ} {s u : ℕ}
    (hu : u ∈ sccIn fl trans C s) : u ∈ C :=
  (aA.mp hu).1
private theorem eK {fl : ℕ} {trans : TL} {C : List ℕ} (nD : C.Nodup)
    (hfuel : C.length ≤ fl) {s u : ℕ} :
    u ∈ sccIn fl trans C s ↔
      u ∈ C ∧ (∃ w1, RunIn trans C s w1 u) ∧ (∃ w2, RunIn trans C u w2 s) := by
 simp only [sccIn, aA, aY, eH, uD nD hfuel]

def IsSCC (trans : TransList) (K : List ℕ) : Prop :=
  K.Nodup ∧ ∀ p ∈ K, ∀ r ∈ K, ∃ w, RunIn trans K p w r
private theorem wB {fl : ℕ} {trans : TL} {C : List ℕ} (nD : C.Nodup)
    (hfuel : C.length ≤ fl) (s : ℕ) :
    IsSCC trans (sccIn fl trans C s) ∧ (∀ u ∈ sccIn fl trans C s, ∀ v ∈ sccIn fl trans C s, ∀ w,
        RunIn trans C u w v → RunIn trans (sccIn fl trans C s) u w v) := by
 let K := sccIn fl trans C s
 have h0 : ∀ u ∈ K, ∀ v ∈ K, ∀ w, RunIn trans C u w v → RunIn trans K u w v := by
  intro u hu v hv w hU
  induction hU with
  | nil hp => exact RunIn.nil hu
  | cons hp he hR ih =>
    rename_i p a mid r w'
    have h1 : mid ∈ K := by
     rw [eK nD hfuel] at hu hv ⊢; obtain ⟨_, ⟨w1, h2⟩, _⟩ := hu; obtain ⟨_, _, ⟨w2, h3⟩⟩ := hv
     exact ⟨hR.start_mem, ⟨w1 ++ [a], h2.append (RunIn.cons hp he (RunIn.nil hR.start_mem))⟩,
      ⟨w' ++ w2, hR.append h3⟩⟩
    exact RunIn.cons hu he (ih h1 hv)
 refine ⟨⟨nD.filter _, fun p hp r hr => ?_⟩, h0⟩
 obtain ⟨_, _, ⟨w1, h2⟩⟩ := (eK nD hfuel).mp hp; obtain ⟨_, ⟨w2, h3⟩, _⟩ := (eK nD hfuel).mp hr
 exact ⟨w1 ++ w2, h0 p hp r hr (w1.append w2) (h2.append h3)⟩
private theorem uA {fl : ℕ} {trans : TL} {C : List ℕ} (nD : C.Nodup)
    (hfuel : C.length ≤ fl) {s t : ℕ} (ht : t ∈ sccIn fl trans C s) :
    sccIn fl trans C t = sccIn fl trans C s := by
 have h2 : ∀ u ∈ C, (natMem u (reachIn fl trans C t) && natMem t (reachIn fl trans C u)) =
  (natMem u (reachIn fl trans C s) && natMem s (reachIn fl trans C u)) := by
  intro u _; rw [lM]; simp only [aY, eH, uD nD hfuel]
  obtain ⟨_, ⟨wst, h0⟩, ⟨wts, h1⟩⟩ := (eK nD hfuel).mp ht
  exact ⟨fun ⟨⟨w1, h3⟩, ⟨w2, h4⟩⟩ => ⟨⟨wst ++ w1, h0.append h3⟩, ⟨w2 ++ wts, h4.append h1⟩⟩,
   fun ⟨⟨w1, h3⟩, ⟨w2, h4⟩⟩ => ⟨⟨wts ++ w1, h1.append h3⟩, ⟨w2 ++ wst, h4.append h0⟩⟩⟩
 simp only [sccIn]; exact filter_congr h2

def sccAlpha (n : ℕ) (trans : TransList) (K : List ℕ) : List ℕ := (List.range n).filter fun a =>
    trans.any (fun e => natMem e.1 K && natMem e.2.2 K && Nat.beq e.2.1 a)
private theorem gP {n : ℕ} {trans : TL} {K : List ℕ} {a : ℕ} :
    a ∈ sccAlpha n trans K ↔
      a < n ∧ ∃ p ∈ K, ∃ r ∈ K, (p, a, r) ∈ trans := by
 simp only [sccAlpha, aA, aM, List.any_eq_true, aY, eH, bF]; constructor
 · rintro ⟨ha, ⟨p, b, r⟩, he, ⟨hp, hr⟩, rfl⟩; exact ⟨ha, p, hp, r, hr, he⟩
 · rintro ⟨ha, p, hp, r, hr, he⟩; exact ⟨ha, (p, a, r), he, ⟨hp, hr⟩, rfl⟩
private theorem vA (n : ℕ) (trans : TL) (K : List ℕ) : (sccAlpha n trans K).Nodup := dQ.filter _
private theorem RunIn.labels_mem_sccAlpha {n : ℕ} {trans : TL} {K : List ℕ}
    (ht : ∀ e ∈ trans, e.2.1 < n) {p r : ℕ} {w : List ℕ}
    (h : RunIn trans K p w r) : ∀ a ∈ w, a ∈ sccAlpha n trans K := by
 induction h with
 | nil _ => simp
 | cons hp he hR ih =>
   intro b hb
   rcases aE.mp hb with rfl | hb
   · exact gP.mpr ⟨ht _ he, _, hp, _, hR.start_mem, he⟩
   · exact ih b hb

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
private theorem mV (f : ℕ → ℕ) (xs : List ℕ) (init : ℕ) :
    (init ≤ xs.foldl (fun b x => max b (f x)) init) ∧
    (∀ x ∈ xs, f x ≤ xs.foldl (fun b x => max b (f x)) init) ∧
    (∀ m, init ≤ m → (∀ x ∈ xs, f x ≤ m) → xs.foldl (fun b x => max b (f x)) init ≤ m) := by
 induction xs generalizing init with
 | nil => exact ⟨le_rfl, by simp, fun _ h _ => h⟩
 | cons x xs ih =>
   obtain ⟨h1, h2, h3⟩ := ih (max init (f x))
   refine ⟨le_trans (iY _ _) h1, fun y hy => ?_, fun m hm aL => ?_⟩
   · rcases aE.mp hy with rfl | hy
     · exact le_trans (dH _ _) h1
     · exact h2 y hy
   · exact h3 m (max_le hm (aL x aC))
      fun y hy => aL y (aD _ hy)
private theorem yL {f : ℕ → ℕ} {xs : List ℕ} {r : ℕ} (hr : 0 < r)
    (eQ : xs.foldl (fun b x => max b (f x)) 0 = r) :
    ∃ x ∈ xs, f x = r := by
 by_contra nT; push Not at nT; have lT : ∀ x ∈ xs, f x ≤ r - 1 := by
  intro x hx; have lE : f x ≤ r := eQ ▸ (mV f xs 0).2.1 x hx; have nE : f x ≠ r := nT x hx; omega
 have := (mV f xs 0).2.2 (r - 1) (bX _) lT; omega
private theorem qZ (n : ℕ) (trans : TL) {K K' : List ℕ}
    (hS : ∀ u ∈ K', u ∈ K) (a : ℕ) :
    ∀ b ∈ sccAlpha n (oV trans a) K', b ∈ sccAlpha n trans K ∧ b ≠ a := by
 intro b hb; obtain ⟨hbn, p, hp, r, hr, he⟩ := gP.mp hb
 simp only [dropLetter, aA, Bool.not_eq_true'] at he
 exact ⟨gP.mpr ⟨hbn, p, hS p hp, r, hS r hr, he.1⟩, fun h => by subst h; simp at he⟩
private theorem sG {n : ℕ} {trans : TL} {K K' : List ℕ}
    (hS : ∀ u ∈ K', u ∈ K) {a : ℕ} (ha : a ∈ sccAlpha n trans K) :
    (sccAlpha n (oV trans a) K').length < (sccAlpha n trans K).length := by
 have h0 := vA n (oV trans a) K'; have h1 := vA n trans K
 have hss : (sccAlpha n (oV trans a) K').toFinset ⊂ (sccAlpha n trans K).toFinset := by
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨a, dE.mpr ha, fun h => (qZ n trans hS a a (dE.mp h)).2 rfl⟩
  · intro b hb
    exact dE.mpr
     (qZ n trans hS a b (dE.mp hb)).1
 have hc := Finset.card_lt_card hss; rwa [fT h0, fT h1] at hc
private theorem wZ (n q : ℕ) : ∀ {d1 d2 : ℕ} {tr : TL} {K : List ℕ},
    (sccAlpha n tr K).length ≤ d1 → (sccAlpha n tr K).length ≤ d2 →
      sccRankAux n q d1 tr K = sccRankAux n q d2 tr K
  | 0, d2, tr, K, h, _ => by
     cases d2 <;> simp [sccRankAux, eq_nil_of_length_eq_zero (Nat.le_zero.mp h)]
  | d1 + 1, 0, tr, K, _, h => by simp [sccRankAux, eq_nil_of_length_eq_zero (Nat.le_zero.mp h)]
  | d1 + 1, d2 + 1, tr, K, h1, h2 => by
    simp only [sccRankAux]; split_ifs; · rfl
    refine aH (1 + ·) (zW 0 fun b a ha => aH (max b) (zW 0 fun c u _ => aH (max c) ?_))
    have := sG (K' := sccIn q (oV tr a) K u) (fun _ => mZ) ha
    dsimp only [oV] at this ⊢; exact wZ n q (by omega) (by omega)
private theorem sS (n : ℕ) (trans : TL) (K : List ℕ) :
    (sccAlpha n trans K).length ≤ n := by
 have h := jU
  (fun a => trans.any fun e => natMem e.1 K && natMem e.2.2 K && Nat.beq e.2.1 a)
  (List.range n)
 rwa [lG] at h

theorem sccRank_unfold (n q : ℕ) (trans : TransList) (K : List ℕ) :
    sccRank n q trans K =
      if (sccAlpha n trans K).isEmpty then 0
      else 1 + (sccAlpha n trans K).foldl (fun best a => max best (K.foldl (fun b u =>
          max b (sccRank n q (dropLetter trans a) (sccIn q (dropLetter trans a) K u))) 0)) 0 := by
 have h1 : sccRank n q trans K = sccRankAux n q (n + 1) trans K := wZ n q (sS n trans K)
   (Nat.le_succ_of_le (sS n trans K))
 rw [h1]; simp only [sccRankAux, sccRank]
private abbrev rUf := @sccRank_unfold

theorem sccRank_eq_zero_iff {n q : ℕ} {trans : TransList} {K : List ℕ} :
    sccRank n q trans K = 0 ↔ sccAlpha n trans K = [] := by
 rw [rUf]; cases sccAlpha n trans K <;> simp
private abbrev rZr := @sccRank_eq_zero_iff
private theorem nZ {n q : ℕ} {trans : TL} {K : List ℕ} :
    0 < sccRank n q trans K ↔ sccAlpha n trans K ≠ [] := by
 rw [Nat.pos_iff_ne_zero, not_iff_not, rZr]

theorem sccRank_le_alpha_length (n q : ℕ) (trans : TransList) (K : List ℕ) :
    sccRank n q trans K ≤ (sccAlpha n trans K).length := by
 have h : ∀ d trans K, (sccAlpha n trans K).length ≤ d →
  sccRank n q trans K ≤ (sccAlpha n trans K).length := by
  intro d; induction d with
  | zero =>
    intro trans K h0; have nL := dD (Nat.le_zero.mp h0); simp [sccRank_eq_zero_iff.mpr nL]
  | succ d ih =>
    intro trans K hL; rw [rUf]
    cases hsig : sccAlpha n trans K with
    | nil => simp
    | cons a0 tl =>
      simp only [isEmpty_cons, aZ, ↓reduceIte, bV]; have bD : (a0 :: tl).foldl (fun best a =>
       let t' := oV trans a
       max best (K.foldl (fun b u => max b (sccRank n q t' (sccIn q t' K u))) 0)) 0 ≤
       tl.length := by
       refine (mV _ (a0 :: tl) 0).2.2 tl.length (bX _) fun a ha => ?_
       refine (mV _ K 0).2.2 tl.length (bX _) fun u _ => ?_
       have lT := sG (K' := sccIn q (oV trans a) K u)
        (fun _ hx => mZ hx) (hsig ▸ ha)
       rw [hsig, bV] at lT hL; exact le_trans (ih _ _ (by omega)) (by omega)
      exact le_trans (Nat.add_le_add_left bD 1) (by omega)
 exact h n trans K (sS n trans K)
private abbrev rLA := @sccRank_le_alpha_length
private theorem eC2 {n q : ℕ} {trans : TL} {K : List ℕ} {r0 : ℕ}
    (hr : sccRank n q trans K = r0 + 1) (a : ℕ) (ha : a ∈ sccAlpha n trans K)
    (u : ℕ) (hu : u ∈ K) :
    sccRank n q (oV trans a) (sccIn q (oV trans a) K u) ≤ r0 := by
 rw [rUf] at hr; have nE : (sccAlpha n trans K).isEmpty = false :=
  List.isEmpty_eq_false_iff.mpr fun h => by simp [h] at ha
 rw [nE] at hr; simp only [aZ, ↓reduceIte] at hr
 have mX : (sccAlpha n trans K).foldl (fun best a =>
  let t' := oV trans a
  max best (K.foldl (fun b u => max b (sccRank n q t' (sccIn q t' K u))) 0)) 0 = r0 :=
  Nat.add_left_cancel (hr.trans (cT r0 1))
 have h1 := (mV (fun u => sccRank n q (oV trans a) (sccIn q (oV trans a) K u)) K 0).2.1 u hu
 have h2 := (mV (fun a => K.foldl (fun b u =>
   max b (sccRank n q (oV trans a) (sccIn q (oV trans a) K u))) 0)
  (sccAlpha n trans K) 0).2.1 a ha
 dsimp only [oV] at mX h1 h2 ⊢; omega
private theorem xA {n q : ℕ} {trans : TL} {K : List ℕ} {r0 : ℕ}
    (hr : sccRank n q trans K = r0 + 1) (hr0 : 0 < r0) :
    ∃ a ∈ sccAlpha n trans K, ∃ u ∈ K,
      sccRank n q (oV trans a) (sccIn q (oV trans a) K u) = r0 := by
 rw [rUf] at hr
 cases h0 : sccAlpha n trans K with
 | nil => simp [h0] at hr
 | cons a0 tl =>
   rw [h0] at hr; simp only [isEmpty_cons, aZ, ↓reduceIte] at hr
   have mX : (a0 :: tl).foldl (fun best a => max best (K.foldl (fun b u =>
     max b (sccRank n q (oV trans a) (sccIn q (oV trans a) K u))) 0)) 0 = r0 := by
    dsimp only [oV] at hr ⊢; omega
   obtain ⟨a, ha, h1⟩ := yL hr0 mX; obtain ⟨u, hu, h2⟩ := yL hr0 h1; exact ⟨a, h0 ▸ ha, u, hu, h2⟩

theorem sccRankTable_eq (n q : ℕ) (trans : TransList) (C : List ℕ) (hnd : C.Nodup)
    (hq : C.length ≤ q) (hCl : ∀ x ∈ C, x < q) :
    (sccRankTable n q trans C).length = 2 ^ n ∧
    ∀ mask < 2 ^ n, ∀ v < q, (((sccRankTable n q trans C)[mask]?).getD [])[v]?.getD 0 =
      sccRank n q (maskTrans trans mask) (sccIn q (maskTrans trans mask) C v) := by
 have htb : ∀ k x j, x.testBit k = true → (x - 2 ^ k).testBit j = (x.testBit j && !j.beq k) :=
   fun k => by
  induction k with
  | zero => intro x j hx; have : x % 2 = 1 :=
     beq_iff_eq.mp (by rwa [Nat.testBit_zero] at hx); cases j <;>
     [simp [Nat.testBit_zero, show (x - 1) % 2 = 0 by omega, Nat.beq];
      simp [Nat.testBit_succ, show (x - 1) / 2 = x / 2 by omega, Nat.beq]]
  | succ k ih =>
    intro x j hx; have hk : (x / 2).testBit k = true := Nat.testBit_succ x k ▸ hx
    have := ge_two_pow_of_testBit hk; have : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
    cases j with
    | zero => simp [Nat.testBit_zero, show (x - 2 ^ (k + 1)) % 2 = x % 2 by omega, Nat.beq]
    | succ j => rw [Nat.testBit_succ, show (x - 2 ^ (k + 1)) / 2 = x / 2 - 2 ^ k by
       omega, ih _ j hk,
       Nat.testBit_succ]; rfl
 let h0 (tbl : List (List ℕ)) (m : ℕ) := tbl ++ [(range q).map fun v =>
  let tm := maskTrans trans m; let K := sccIn q tm C v; let sig := sccAlpha n tm K
  if sig.isEmpty then 0 else 1 + sig.foldl (fun best a =>
   max best (K.foldl (fun b u => max b ((((tbl[m - 2 ^ a]?).getD [])[u]?).getD 0)) 0)) 0]
 suffices hp : ∀ m ≤ 2 ^ n, let tbl := (range m).foldl h0 []
  tbl.length = m ∧ ∀ mask < m, ∀ v < q, ((tbl[mask]?).getD [])[v]?.getD 0 =
   sccRank n q (maskTrans trans mask) (sccIn q (maskTrans trans mask) C v) from hp (2 ^ n) le_rfl
 intro m; induction m with
 | zero => exact fun _ => ⟨rfl, fun _ h => (not_lt_zero _ h).elim⟩
 | succ m ih =>
   intro hm; obtain ⟨hl, pR⟩ := ih (le_of_succ_le hm); rw [range_succ, fV, bU, iU]
   refine ⟨by rw [cQ, hl, length_singleton], fun mk mK v hv => ?_⟩
   rcases cP (cH.mp mK) with lT | rfl
   · rw [getElem?_append_left (hl.symm ▸ lT)]; exact pR mk lT v hv
   · simp only [h0, getElem?_append_right hl.le, hl, Nat.sub_self, getElem?_cons_zero,
      Option.getD_some,
      getElem?_map, getElem?_range hv, Option.map_some]; rw [rUf]
     let tm := maskTrans trans mk; let K := sccIn q tm C v; split_ifs; · rfl
     refine aH (1 + ·) (zW 0 fun b1 a ha => aH (max b1) (zW 0 fun b2 u hu => aH (max b2) ?_))
     obtain ⟨_, _, _, _, _, e0⟩ := gP.mp ha; have bT : mk.testBit a = true := (aA.mp e0).2
     have dS : ∀ e ∈ oV tm a, e ∈ tm := fun _ h => (aA.mp h).1
     have rK : ∀ {s1 s2 w}, s1 ∈ K → s2 ∈ K → RunIn (oV tm a) C s1 w s2 →
      RunIn (oV tm a) K s1 w s2 := fun h1 h2 hr => by
      induction hr with
      | nil => exact .nil h1
      | cons hc0 e hr' ihr =>
        obtain ⟨_, hwr⟩ := (wB (trans := tm) hnd hq v).1.2 _ h2 _ h1; refine .cons h1 e (ihr ?_ h2)
        rw [show K = sccIn q tm C _ from (uA hnd hq h1).symm]
        exact (eK hnd hq).mpr ⟨hr'.start_mem, ⟨_, .cons hc0 (dS _ e) (.nil hr'.start_mem)⟩,
         ⟨_, (hr'.mono dS fun _ => id).append (hwr.mono (fun _ => id) fun _ => mZ)⟩⟩
     have sE : sccIn q (oV tm a) C u = sccIn q (oV tm a) K u := by
      have iF (x : ℕ) : x ∈ sccIn q (oV tm a) C u ↔ x ∈ sccIn q (oV tm a) K u := by
       rw [eK hnd hq, eK (C := K) (hnd.filter _) ((jU _ C).trans hq)]
       exact ⟨fun ⟨_, ⟨w1, h1⟩, w2, h2⟩ =>
        have hx : x ∈ K := by
         rw [show K = sccIn q tm C u from (uA hnd hq hu).symm]
         exact (eK hnd hq).mpr ⟨h1.end_mem, ⟨w1, h1.mono dS fun _ => id⟩, ⟨w2, h2.mono dS fun _ =>
           id⟩⟩
        ⟨hx, ⟨w1, rK hu hx h1⟩, ⟨w2, rK hx hu h2⟩⟩,
        fun ⟨hx, ⟨w1, h1⟩, w2, h2⟩ => ⟨mZ hx, ⟨w1, h1.mono (fun _ => id) fun _ => mZ⟩,
         ⟨w2, h2.mono (fun _ => id) fun _ => mZ⟩⟩⟩
      simp only [sccIn, K, List.filter_filter]; refine filter_congr fun x hx => lM.mpr ?_
      exact ⟨fun h => let r := aA.mp ((iF x).mp (aA.mpr ⟨hx, h⟩))
       aY _ _ |>.mpr ⟨r.2, (aA.mp r.1).2⟩,
       fun h => by rw [aY] at h; exact (aA.mp ((iF x).mpr (aA.mpr ⟨aA.mpr ⟨hx, h.2⟩, h.1⟩))).2⟩
     rw [pR _ (Nat.sub_lt ((tpp a).trans_le (ge_two_pow_of_testBit bT)) (tpp a))
      u (hCl u (mZ hu)), show maskTrans trans (mk - 2 ^ a) = oV tm a by
       simp only [maskTrans, dropLetter, tm, filter_filter]
       exact filter_congr fun e _ => (htb a mk e.2.1 bT).trans (Bool.and_comm ..), sE]
private theorem eC9 {A B : Set (List ℕ)} : oZ A → oZ B → oZ (A ∪ B)
  | ⟨m, hm⟩, ⟨k, hk⟩ => ⟨max m k, fun w hw a ha => hw.elim (fun h => (hm w h a ha).trans_le (iY ..))
     fun h => (hk w h a ha).trans_le (dH ..)⟩
private theorem sX {B : Type} (xs : List B) (F : B → Set (List ℕ))
    (h : ∀ x ∈ xs, oZ (F x)) : oZ (⋃ x ∈ xs, F x) := by
 induction xs with
 | nil => exact ⟨0, fun _ m => by simp at m⟩
 | cons x xs ih =>
   rw [show (⋃ a ∈ x :: xs, F a) = F x ∪ ⋃ a ∈ xs, F a by ext; simp]
   exact eC9 (h x aC) (ih fun y m => h y (aD _ m))
private theorem qD {A B : Set (List ℕ)} (h : A ⊆ B) : oZ B → oZ A
  | ⟨k, hk⟩ => ⟨k, fun w hw => hk w (h hw)⟩
private theorem vU {B : Type} {c : B} {p : B → Bool} :
    ∀ {xs : List B}, c ∈ xs → p c = false → (xs.filter p).length < xs.length
  | x :: xs, h, hf => by
    rcases aE.mp h with rfl | m
    · rw [filter_cons_of_neg (by simp [hf]), length_cons]; exact fY (jU p xs)
    · have h1 := vU m hf; cases hx : p x <;> simp only [dK, hx, ↓reduceIte, aZ, bV] <;> omega
private theorem zU {B : Type} {c : B} {p q : B → Bool} (c1 : p c = false)
    (c2 : q c = true) {xs : List B} (hm : c ∈ xs) (hi : ∀ x ∈ xs, p x = true → q x = true) :
    (xs.filter p).length < (xs.filter q).length := by
 induction xs with
 | nil => cases hm
 | cons x xs ih =>
   rcases aE.mp hm with rfl | hm'
   · simp only [dK, c1, c2, aZ, ↓reduceIte, bV]; refine fY ?_
     have h1 := fun z m => hi z (aD c m); clear ih hm hi
     induction xs with
     | nil => exact le_rfl
     | cons y ys iy =>
       have := iy fun z m => h1 z (aD y m)
       cases hp : p y
       · cases hq : q y <;> simp [hp, hq] <;> omega
       · simp [hp, h1 y mem_cons_self hp, this]
   · have := ih hm' fun z m => hi z (aD x m)
     cases hp : p x
     · cases hq : q x <;> simp [hp, hq] <;> omega
     · simp [hp, hi x mem_cons_self hp]; omega
private def tD {B : Type} [LinearOrder B] :
    (Σ K : ℕ, Fin K → B) → (Σ K : ℕ, Fin K → B) → Prop
  | ⟨K1, f1⟩, ⟨K2, f2⟩ => K1 < K2 ∨
    ∃ h : K1 = K2, ∃ j : Fin K1, f1 j < f2 (j.cast h) ∧ ∀ i : Fin K1, i < j → f1 i = f2 (i.cast h)
private theorem qS {B : Type} [LinearOrder B] [IsWellOrder B (· < ·)] :
    IsWellOrder (Σ K : ℕ, Fin K → B) tD := by
 let lx K (f g : Fin K → B) := ∃ j, f j < g j ∧ ∀ i < j, f i = g i
 have : Std.Trichotomous (tD (B := B)) := ⟨fun ⟨K1, f⟩ ⟨K2, g⟩ h1 h2 => by
  rcases fU K1 K2 with h | rfl | h; · cases h1 (Or.inl h)
  · refine aH (Sigma.mk K1) (funext fun i => by_contra fun hn => ?_)
    have hex : ∃ j, f j ≠ g j := ⟨i, hn⟩
    let wfin : WellFounded ((· < ·) : Fin K1 → Fin K1 → Prop) := wellFounded_lt; let m := wfin.min _ hex
    have hm k (hk : k < m) : f k = g k := by_contra fun h => wfin.not_lt_min _ h hk
    exact (lt_or_gt_of_ne (wfin.min_mem _ hex)).elim
     (fun h => h1 (Or.inr ⟨rfl, m, h, hm⟩)) fun h => h2 (Or.inr ⟨rfl, m, h, fun k l =>
       (hm k l).symm⟩)
  · cases h2 (Or.inl h)⟩
 have : IsTrans (Σ K : ℕ, Fin K → B) tD := ⟨by
  rintro ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ (h1 | ⟨rfl, j1, l1, m1⟩) (h2 | ⟨rfl, j2, l2, m2⟩)
  · exact Or.inl (h1.trans h2)
  · exact Or.inl h1
  · exact Or.inl h2
  · rcases fU j1 j2 with h | rfl | h
    · exact Or.inr ⟨rfl, j1, m2 j1 h ▸ l1, fun i l => (m1 i l).trans (m2 i (l.trans h))⟩
    · exact Or.inr ⟨rfl, j1, l1.trans l2, fun i l => (m1 i l).trans (m2 i l)⟩
    · exact Or.inr ⟨rfl, j2, (m1 j2 h).symm ▸ l2, fun i l => (m1 i (l.trans h)).trans (m2 i l)⟩⟩
 have fW (K : ℕ) : WellFounded (lx K) := by
  induction K with
  | zero => exact ⟨fun f => .intro f fun _ ⟨j, _⟩ => j.elim0⟩
  | succ K iK =>
    have hd b0 tl (ib : ∀ f, f 0 < b0 → Acc (lx (K + 1)) f) : Acc (lx (K + 1)) (Fin.cons b0 tl) :=
     iK.induction (C :=
       fun tl => Acc (lx (K + 1)) (Fin.cons b0 tl)) tl fun tl it => Acc.intro _ fun g ⟨j, hl, hm⟩ =>
      Fin.cases (fun h _ => ib g (by simpa using h)) (fun j' h hm =>
       (show g = Fin.cons b0 (Fin.tail g) from funext (Fin.cases (by simpa using hm 0 j'.succ_pos)
         fun _ => rfl)) ▸
       it _ ⟨j', by
         simpa [Fin.tail] using h, fun i l => by
           simpa [Fin.tail] using hm i.succ (Fin.succ_lt_succ_iff.mpr l)⟩)
       j hl hm
    suffices ha : ∀ b0 (g : Fin (K + 1) → B), g 0 = b0 → Acc (lx (K + 1)) g from ⟨fun f =>
      ha _ f rfl⟩
    exact fun b0 => (inferInstance : IsWellOrder B (· < ·)).wf.induction
     (C := fun b0 => ∀ g : Fin (K + 1) → B, g 0 = b0 → Acc (lx (K + 1)) g) b0 fun b0 ib g e =>
     (show g = Fin.cons b0 (Fin.tail g) from funext (Fin.cases e fun _ => rfl)) ▸ hd b0 _ fun h l =>
       ib _ l h rfl
 have hwf_tD : WellFounded (tD (B := B)) := ⟨fun ⟨K, f⟩ => by
  revert f; exact Nat.strongRecOn (motive :=
    fun K => ∀ f : Fin K → B, Acc tD ⟨K, f⟩) K fun K iK f =>
   (fW K).induction (C := fun f => Acc tD ⟨K, f⟩) f fun f iF =>
    Acc.intro _ fun ⟨K', g⟩ h => h.elim (fun l => iK K' l g) fun ⟨e, r⟩ =>
      by cases e; exact iF g r⟩
 exact { irrefl := fun ⟨K, f⟩ h => h.elim (Nat.lt_irrefl K) fun ⟨e, j, hj, _⟩ => by cases e; exact lt_irrefl _ hj, wf := hwf_tD }
private theorem uN (d : ℕ) :
    @type (Σ K : ℕ, Fin K → (ω ^ (ω ^ (d : Ordinal.{0}))).ToType)
      tD qS ≥ ω ^ (ω ^ ((d + 1 : ℕ) : Ordinal.{0})) := by
 let b := ω ^ (ω ^ (d : Ordinal.{0}))
 have : IsWellOrder (Σ K : ℕ, Fin K → b.ToType) tD := qS
 let lexK (K : ℕ) (f1 f2 : Fin K → b.ToType) : Prop := ∃ j, f1 j < f2 j ∧ ∀ i < j, f1 i = f2 i
 have h0 : ∀ K, IsWellOrder (Fin K → b.ToType) (lexK K) := fun K =>
  @RelEmbedding.isWellOrder _ _ (lexK K) (tD (B := b.ToType))
   { toFun := fun f => ⟨K, f⟩
     inj' := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
     map_rel_iff' := fun {_ _} =>
      ⟨fun h => h.elim (False.elim ∘ lt_irrefl K) fun ⟨_, r⟩ => r, fun r => Or.inr ⟨rfl, r⟩⟩ }
   qS
 have h1 : ∀ K : ℕ, b ^ (K : Ordinal.{0}) ≤ @type _ (lexK K) (h0 K) := fun K => by
  induction K with
  | zero =>
    have := h0 0; have : Nonempty (Fin 0 → b.ToType) := ⟨Fin.elim0⟩
    rw [Nat.cast_zero, opow_zero, Order.one_le_iff_pos, pos_iff_ne_zero]
    exact type_ne_zero_iff_nonempty.mpr inferInstance
  | succ K ih =>
    have := h0 K; have := h0 (K + 1)
    have eB : type (Prod.Lex (· < ·) (lexK K)) ≤ type (lexK (K + 1)) :=
     lQ.mpr ⟨RelEmbedding.ofMonotone (fun p => Fin.cons p.1 p.2)
      fun {p1 p2} h => by
      rcases Prod.lex_iff.mp h with hl | ⟨he, j, hl, hm⟩
      · exact ⟨0, by simpa using hl, fun i hi => (not_lt_zero i.1 hi).elim⟩
      · exact ⟨j.succ, by simpa using hl, fun i hi =>
         Fin.cases (fun _ => he) (fun i' hi' => hm i' (Fin.succ_lt_succ_iff.mp hi')) i hi⟩⟩
    rw [Nat.cast_succ, opow_add_one]
    exact (mul_le_mul_left ih b).trans ((by simp [type_prod_lex] : _ = _).symm.trans_le eB)
 have aL : ∀ K : ℕ, b ^ (K : Ordinal.{0}) ≤ type (tD (B := b.ToType)) := fun K => by
  have := h0 K
  exact (h1 K).trans (lQ.mpr
   ⟨RelEmbedding.ofMonotone (fun f : Fin K → b.ToType =>
     (⟨K, f⟩ : Σ M, Fin M → b.ToType)) fun {_ _} r => Or.inr ⟨rfl, r⟩⟩)
 by_contra lT
 have h2 := lV (d : Ordinal.{0}) lC; obtain ⟨u, hu, m, hum⟩ := (oD (lV _ lC)).mp (not_le.mp lT)
 rw [Nat.cast_succ, opow_add_one, Ordinal.lt_mul_iff_div_lt h2] at hu
 obtain ⟨K0, hK0⟩ := lt_omega0.mp hu
 have huK : u < ω ^ (d : Ordinal.{0}) * ((K0 + 1 : ℕ) : Ordinal.{0}) := by
  rw [← Ordinal.div_add_mod u (ω ^ (d : Ordinal.{0})), hK0, Nat.cast_succ, dG]
  exact (cL _).mpr (Ordinal.mod_lt u h2)
 exact bJ (aL (K0 + 1)) (hum.trans_le (by
  rw [show b ^ ((K0 + 1 : ℕ) : Ordinal.{0}) = _ from (opow_mul ω _ _).symm]
  exact (oB (lB m) huK).le))
private theorem zS (x : (ω : Ordinal).ToType) :
    ∃ k : ℕ, (k : Ordinal) = typein ((· < ·) : (ω : Ordinal).ToType → _ → Prop) x :=
  let ⟨k, hk⟩ := lt_omega0.mp (by
    simpa using typein_lt_type ((· < ·) : (ω : Ordinal).ToType → _ → Prop) x); ⟨k, hk.symm⟩

theorem exists_robust_scc_seq (n q : ℕ) :
    ∀ {r : ℕ}, 1 ≤ r → ∀ {trans : TransList} {K : List ℕ},
      IsSCC trans K → K.length ≤ q → (∀ e ∈ trans, e.2.1 < n) → sccRank n q trans K = r →
      ∀ {p p' : ℕ}, p ∈ K → p' ∈ K → ∀ (M : ℕ),
        ∃ f : (ω ^ (ω ^ ((r - 1 : ℕ) : Ordinal.{0}))).ToType → List ℕ,
          (∀ x, f x ∈ sccLang trans K p p') ∧
          (∀ x y, x < y → ∀ P S : List ℕ, P.length + S.length ≤ M → ¬ f y <+ P ++ f x ++ S) := by
 intro r hr; obtain ⟨d, rfl⟩ : ∃ d, r = d + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
 induction d with
 | zero =>
   intro tr K hK _ _ rK p p' hp hp' M
   obtain ⟨a, ha⟩ := fX _ (nZ.mp (by omega : 0 < sccRank n q tr K))
   obtain ⟨_, s, hs, t, ht, he⟩ := gP.mp ha
   obtain ⟨uI, h1⟩ := hK.2 p hp s hs; obtain ⟨wt, wT⟩ := hK.2 t ht s hs; obtain ⟨uO, h2⟩ :=
     hK.2 s hs p' hp'
   have ho : ∀ x : (ω ^ (ω ^ ((0 + 1 - 1 : ℕ) : Ordinal.{0}))).ToType,
    ∃ m : ℕ,
      typein ((· < ·) : (ω ^ (ω ^ ((0 + 1 - 1 : ℕ) : Ordinal.{0}))).ToType → _ → Prop) x = m :=
       fun x =>
    lt_omega0.mp (by simpa using typein_lt_self x)
   let g x := (ho x).choose
   refine ⟨fun x => uI ++ sZ (a :: wt) ((M + 1) * g x) ++ uO,
    fun _ => (h1.append (.wordPow hs (.cons hs he wT) _)).append h2, fun x y h3 P S pS hs' => ?_⟩
   have hg : g x < g y := iB (α := Ordinal.{0}).mp (by
    rw [← (ho x).choose_spec, ← (ho y).choose_spec]; exact (typein _).map_rel_iff.mpr h3)
   have hl := hs'.length_le; simp only [cQ, eD3, bV] at hl
   have := iH (wt.length + 1) (lW (M + 1) hg)
   have : M + 1 ≤ (M + 1) * (wt.length + 1) := fR _ (bM _); simp only [Nat.mul_succ, jX] at *; omega
 | succ d ih =>
   intro tr K hK h6 tN rK p p' hp hp' M; obtain ⟨a, ha, u0, _, sR⟩ := xA rK (bM d)
   let t' := oV tr a; let K' := sccIn q t' K u0
   have ht' : ∀ e ∈ t', e.2.1 < n := fun e h => tN e (aA.mp h).1
   obtain ⟨_, hb0⟩ := fX _ ((@nZ n q t' K').mp (sR ▸ bM d))
   obtain ⟨_, s, hs', _, _, _⟩ := gP.mp hb0; have hs : s ∈ K := mZ hs'
   obtain ⟨_, p1, h7, r1, hr1, eA⟩ := gP.mp ha
   obtain ⟨uI, h1⟩ := hK.2 p hp s hs; obtain ⟨w1, hw1⟩ := hK.2 s hs p1 h7
   obtain ⟨w2, hw2⟩ := hK.2 r1 hr1 s hs; obtain ⟨uO, h2⟩ := hK.2 s hs p' hp'
   let Z := sZ (w1 ++ a :: w2) (M + 1)
   have zC : M + 1 ≤ Z.count a :=
     (eD4 (w1 ++ a :: w2) (M + 1) a).symm ▸ Nat.le_mul_of_pos_right _ (by simp)
   obtain ⟨f0, fM, hfA⟩ := ih (bM d) (wB hK.1 h6 u0).1
    ((jU _ K).trans h6) ht' sR hs' hs' (2 * Z.length)
   let b : Ordinal.{0} := ω ^ (ω ^ (d : Ordinal.{0}))
   have zF {m} (g : Fin m → b.ToType) w (hw : w ∈ ofFn (f0 ∘ g)) : w.count a = 0 := by
    obtain ⟨i, rfl⟩ := mem_ofFn.mp hw; exact jN.mpr fun hm =>
     (qZ n tr (fun _ => mZ) a a ((fM (g i)).labels_mem_sccAlpha ht' a hm)).2 rfl
   have := qS (B := b.ToType); obtain ⟨h0⟩ := Ordinal.type_le_iff'.mp (by simpa using uN d :
    type ((· < ·) : (ω ^ (ω ^ ((d + 1 : ℕ) : Ordinal.{0}))).ToType → _ → Prop) ≤ type (tD (B :=
      b.ToType)))
   refine ⟨fun x => uI ++ mE Z (ofFn (f0 ∘ (h0 x).2)) ++ uO, fun x =>
    (h1.append (.sepJoin (.wordPow hs (hw1.append (.cons h7 eA hw2)) _) fun _ hw => by
     obtain ⟨i, rfl⟩ := mem_ofFn.mp hw
     exact (fM _).mono (fun _ h => (aA.mp h).1) fun _ => mZ)).append h2,
    fun x y h3 P S pS hS => ?_⟩
   have pA : P.count a + S.count a ≤ M := (nal count_le_length count_le_length).trans pS
   have lX := h0.map_rel_iff.mpr h3
   dsimp only at hS; rcases hx : h0 x with ⟨K1, g1⟩; rcases hy : h0 y with ⟨K2, g2⟩; rw [hx,
     hy] at lX hS
   rcases lX with lT | ⟨rfl, j, hj, _⟩
   · have hc := eB5 hS a; simp only [jE, nH a Z (zF _), length_ofFn] at hc
     have := iH (Z.count a) (show K1 + 2 ≤ K2 + 1 by omega)
     rw [show (K1 + 2) * Z.count a = (K1 + 1) * Z.count a + Z.count a by rw [dT]] at this; omega
   · have sP (g : Fin K1 → b.ToType) : ofFn (f0 ∘ g) =
      (ofFn (f0 ∘ g)).take j.1 ++ f0 (g j) :: (ofFn (f0 ∘ g)).drop (j.1 + 1) := by
      conv_lhs => rw [← take_append_drop j.1 (ofFn (f0 ∘ g)), drop_eq_getElem_cons (by simp)]; simp
     have pR : ∀ ws, ∃ p, mE Z ws = p ++ Z := fun ws => by
      induction ws with | nil => exact ⟨[], rfl⟩ | cons w _ iw =>
       obtain ⟨p, e⟩ := iw; exact ⟨Z ++ w ++ p, by simp [mE, e, append_assoc]⟩
     have hsf (ws : List (List ℕ)) : ∃ s, mE Z ws = Z ++ s := by
      cases ws with | nil => exact ⟨[], by simp [mE]⟩
                    | cons w ws => exact ⟨w ++ mE Z ws, by simp [mE, append_assoc]⟩
     obtain ⟨h4, h8⟩ := pR ((ofFn (f0 ∘ g1)).take j.1)
     obtain ⟨h5, sE⟩ := hsf ((ofFn (f0 ∘ g1)).drop (j.1 + 1))
     have hpc := aH (count a) h8; have sC := aH (count a) sE
     simp only [jE, nH a Z (fun _ m => zF g1 _ (fC m)), nH a Z (fun _ m => zF g1 _ (fS m)), jK, lN,
      length_ofFn, min_eq_left j.2.le, Nat.succ_mul] at hpc sC
     rw [sP g1, sP g2, eA6, eA6, h8, sE] at hS
     refine hfA (g1 j) (g2 j) hj Z Z (by omega) (wJ a
      (vL := P ++ uI ++ h4) (zL := Z) (v := f0 (g1 j)) (zR := Z) (vR := h5 ++ uO ++ S)
      (by rw [show P ++ (uI ++ (h4 ++ Z ++ f0 (g1 j) ++ (Z ++ h5)) ++ uO) ++ S =
           (P ++ uI ++ h4) ++ Z ++ f0 (g1 j) ++ Z ++ (h5 ++ uO ++ S) by simp only [aJ],
          show uI ++ (mE Z ((ofFn (f0 ∘ g2)).take j.1) ++ f0 (g2 j) ++ mE Z ((ofFn (f0 ∘ g2)).drop
            (j.1 + 1))) ++ uO =
           (uI ++ mE Z ((ofFn (f0 ∘ g2)).take j.1)) ++ f0 (g2 j) ++ (mE Z ((ofFn (f0 ∘ g2)).drop
             (j.1 + 1)) ++ uO) by simp only [aJ]] at hS; exact hS) ?_ ?_) <;>
      simp only [jE, nH a Z (fun _ m => zF g2 _ (fC m)), nH a Z (fun _ m => zF g2 _ (fS m)), jK, lN,
       length_ofFn, min_eq_left j.2.le, Nat.succ_mul] <;> omega
private abbrev xRS := @exists_robust_scc_seq

def langConcat {α : Type*} : List (Set (List α)) → Set (List α)
  | [] => {[]}
  | L :: Ls => langAppend L (langConcat Ls)
private theorem kR {n : ℕ} {trans : TL} (tN : ∀ e ∈ trans, e.2.1 < n)
    (C : List ℕ) (p r : ℕ) : oZ (sccLang trans C p r) :=
  ⟨n, fun _ hw a ha => (gP.mp (hw.labels_mem_sccAlpha tN a ha)).1⟩
private theorem qB : ∀ {Ls : List (Set (List ℕ))},
    (∀ L ∈ Ls, oZ L) → oZ (langConcat Ls)
  | [], _ => ⟨0, by simp [langConcat]⟩
  | L :: _, h => qC (h L aC)
     (qB fun _ m => h _ (aD _ m))
private theorem kX (r : Ordinal.{0}) :
    ∀ {Ls : List (Set (List ℕ))}, (∀ L ∈ Ls, oZ L) →
      (∀ L ∈ Ls, subwordOrdinal L < ω ^ (ω ^ r)) → subwordOrdinal (langConcat Ls) < ω ^ (ω ^ r)
  | [], _, _ => by
    rw [langConcat, gV, ← opow_zero ω]; exact (cG aX).mpr (bY r bH)
  | L :: _, hb, hL => qQ r
     (hb L aC) (qB fun _ m => hb _ (aD _ m))
     (hL L aC) (kX r (fun _ m => hb _ (aD _ m)) fun _ m => hL _ (aD _ m))
private theorem zT {r0 n : ℕ} {L H : Set (List ℕ)} {es : TL}
    {A B : ℕ × ℕ × ℕ → Set (List ℕ)} (hsub : L ⊆ H ∪ ⋃ e ∈ es, langConcat [A e, {[e.2.1]}, B e])
    (hbH : oZ H) (hH : subwordOrdinal H < ω ^ (ω ^ (r0 : Ordinal.{0})))
    (eN : ∀ e ∈ es, e.2.1 < n) (hbA : ∀ e ∈ es, oZ (A e)) (hbB : ∀ e ∈ es, oZ (B e))
    (hA : ∀ e ∈ es, subwordOrdinal (A e) < ω ^ (ω ^ (r0 : Ordinal.{0})))
    (hB : ∀ e ∈ es, subwordOrdinal (B e) < ω ^ (ω ^ (r0 : Ordinal.{0}))) :
    subwordOrdinal L < ω ^ (ω ^ (r0 : Ordinal.{0})) := by
 have h1 : (1 : Ordinal.{0}) < ω ^ (ω ^ (r0 : Ordinal.{0})) := by
  rw [← opow_zero ω]; exact (cG aX).mpr (bY _ bH)
 have h0 : ∀ e ∈ es, ∀ S ∈ ([A e, {[e.2.1]}, B e] : List _), oZ S := fun e he S hS => by
  rcases by simpa using hS with rfl | rfl | rfl
  · exact hbA e he
  · exact ⟨n, fun _ hw _ hc => (bC.mp ((cX.mp hw) ▸ hc)) ▸ eN e he⟩
  · exact hbB e he
 have h2 : oZ (⋃ e ∈ es, langConcat [A e, {[e.2.1]}, B e]) :=
  sX es _ fun e he => qB (h0 e he)
 refine (gA hsub (eC9 hbH h2)).trans_lt
  ((kA hbH h2).trans_lt (eD hH ?_))
 refine (nU es _ fun e he => qB (h0 e he)).trans_lt
  (tH fun _ ho => ?_)
 obtain ⟨e, he, rfl⟩ := aF.mp ho; refine kX _ (h0 e he) fun S hS => ?_
 rcases by simpa using hS with rfl | rfl | rfl
 · exact hA e he
 · rwa [gV]
 · exact hB e he
private theorem zY (n q : ℕ) (trans : TL) (tN : ∀ e ∈ trans, e.2.1 < n)
    (C : List ℕ) (nD : C.Nodup) (hCq : C.length ≤ q) (r0 : ℕ)
    (bD : ∀ u ∈ C, sccAlpha n trans (sccIn q trans C u) ≠ [] →
      subwordOrdinal (sccLang trans (sccIn q trans C u) u u) < ω ^ (ω ^ (r0 : Ordinal.{0})) ∧
      ∀ p1 ∈ sccIn q trans C u, ∀ p2 ∈ sccIn q trans C u,
        subwordOrdinal (sccLang trans (sccIn q trans C u) p1 p2) < ω ^ (ω ^ (r0 : Ordinal.{0}))) :
    ∀ p r, subwordOrdinal (sccLang trans C p r) < ω ^ (ω ^ (r0 : Ordinal.{0})) := by
 have h4 : (0 : Ordinal.{0}) < ω ^ (ω ^ (r0 : Ordinal.{0})) := bY _ bH
 have h7 : (1 : Ordinal.{0}) < ω ^ (ω ^ (r0 : Ordinal.{0})) := by
  rw [← opow_zero ω]; exact (cG aX).mpr (bY _ bH)
 have hC : ∀ (k : ℕ) (h0 : List ℕ), h0.length ≤ k → (∀ x ∈ h0, x ∈ C) →
  (∀ x ∈ h0, ∀ y ∈ sccIn q trans C x, y ∈ h0) →
  ∀ p r, subwordOrdinal (sccLang trans h0 p r) < ω ^ (ω ^ (r0 : Ordinal.{0})) := fun k => by
  induction k with
  | zero =>
    intro h0 hl _ _ p r; rw [show sccLang trans h0 p r = ∅ from eq_empty_of_forall_notMem fun _ h =>
     bK (dD (Nat.le_zero.mp hl) ▸ h.start_mem),
     gF]; exact h4
  | succ k ih =>
    intro h0 hl h3 h8 p r; by_cases hp : p ∈ h0
    · let Kp := sccIn q trans C p
      have h9 : p ∈ Kp := (eK nD hCq).mpr ⟨h3 p hp, ⟨[], .nil (h3 p hp)⟩, ⟨[], .nil (h3 p hp)⟩⟩
      let rem' := h0.filter (!natMem · Kp)
      have hlen' : rem'.length ≤ k :=
       Nat.le_of_lt_succ ((vU hp (by simp [eH.mpr h9])).trans_le hl)
      have hmem' : ∀ {x}, x ∈ h0 → x ∉ Kp → x ∈ rem' := fun hx hn =>
       aA.mpr ⟨hx, Bool.not_eq_true' _ |>.mpr (bG.mpr (hn ∘ eH.mp))⟩
      have hrCl' : ∀ x ∈ rem', ∀ y ∈ sccIn q trans C x, y ∈ rem' := fun x hx y hy => by
       obtain ⟨h6, hnk⟩ := aA.mp hx; refine hmem' (h8 x h6 y hy) fun hyK => ?_
       have h1 : sccIn q trans C x = Kp := (uA nD hCq hy).symm.trans (uA nD hCq hyK)
       have hxK : x ∈ Kp := h1 ▸
        (eK nD hCq).mpr ⟨h3 x h6, ⟨[], .nil (h3 x h6)⟩, ⟨[], .nil (h3 x h6)⟩⟩
       simp [eH.mpr hxK] at hnk
      have h5 : ∀ s1 ∈ Kp, subwordOrdinal (sccLang trans Kp p s1) < ω ^ (ω ^ (r0 : Ordinal.{0})) :=
       fun s1 hs1 => by
        by_cases he : sccAlpha n trans Kp = []
        · refine (gA (L2 := {[]}) (fun _ hw => ?_) ⟨1, by simp⟩).trans_lt
           (gV ([] : List ℕ) ▸ h7)
          cases hw with
          | nil => rfl
          | cons h1 e h2 => cases he ▸ gP.mpr ⟨tN _ e, _, h1, _, h2.start_mem, e⟩
        · exact (bD p (h3 p hp) he).2 p h9 s1 hs1
      let es := trans.filter fun e => natMem e.1 Kp && natMem e.2.2 rem'
      refine zT (es := es) (H := if r ∈ Kp then sccLang trans Kp p r else ∅)
       (fun w hw => ?_) (by split_ifs <;> [exact kR tN Kp p r; exact ⟨0, by simp⟩])
       (by split_ifs with h <;> [exact h5 r h; exact gF ▸ h4])
       (fun e h => tN e (aA.mp h).1) (fun e _ => kR tN Kp p e.1)
       (fun e _ => kR tN rem' e.2.2 r)
       (fun e h => h5 e.1 (eH.mp ((aY _ _).mp (aA.mp h).2).1))
       fun e _ => ih rem' hlen' (fun _ h => h3 _ (aA.mp h).1) hrCl' e.2.2 r
      have hnr : ∀ {x y v}, RunIn trans h0 x v y → (∃ wx, RunIn trans C p wx x) →
       x ∉ Kp → RunIn trans rem' x v y := by
       intro _ _ _ hr; induction hr with
       | nil hx => exact fun _ hn => .nil (hmem' hx hn)
       | cons hx e hr' ihr =>
         exact fun ⟨wx, g0⟩ hn => .cons (hmem' hx hn) e
          (ihr ⟨_, g0.append (.cons (h3 _ hx) e (.nil (h3 _ hr'.start_mem)))⟩ fun h1 =>
           hn (let ⟨_, _, _, hwq⟩ := (eK nD hCq).mp h1
            (eK nD hCq).mpr ⟨h3 _ hx, ⟨wx, g0⟩, ⟨_, .cons (h3 _ hx) e hwq⟩⟩))
      have sP : ∀ {s u}, RunIn trans h0 s u r → s ∈ Kp → (r ∈ Kp ∧ RunIn trans Kp s u r) ∨
       ∃ e ∈ es, ∃ u1 u2, u = u1 ++ e.2.1 :: u2 ∧ RunIn trans Kp s u1 e.1 ∧
        RunIn trans rem' e.2.2 u2 r := fun hr => by
       clear hw; induction hr with
       | nil => exact fun hs => Or.inl ⟨hs, .nil hs⟩
       | @cons s0 a m _ u' sR he hr' ihs =>
         intro hs; by_cases hm : m ∈ Kp
         · exact (ihs hm).elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1, .cons hs he h2⟩)
            fun ⟨e, hc, u1, u2, eu, h1, h2⟩ =>
              Or.inr ⟨e, hc, a :: u1, u2, eu ▸ rfl, .cons hs he h1, h2⟩
         · obtain ⟨_, ⟨wp, hwp⟩, _⟩ := (eK nD hCq).mp hs
           have h2 := hnr hr' ⟨_, hwp.append (.cons (h3 _ sR) he (.nil (h3 _ hr'.start_mem)))⟩ hm
           exact Or.inr ⟨(s0, a, m), aA.mpr
            ⟨he, by simp [eH.mpr hs, eH.mpr h2.start_mem]⟩, [], u', rfl, .nil hs, h2⟩
      exact (sP hw h9).elim (fun ⟨h1, h2⟩ =>
        Or.inl (by rwa [if_pos h1])) fun ⟨e, hc, u1, u2, eu, h1, h2⟩ =>
       Or.inr <| mem_iUnion₂.mpr ⟨e, hc, u1, h1, _, ⟨[e.2.1], rfl, u2, ⟨u2, h2, [], rfl, by simp⟩,
         rfl⟩, eu.symm⟩
    · rw [show sccLang trans h0 p r = ∅ from eq_empty_of_forall_notMem fun _ h => hp h.start_mem,
       gF]; exact h4
 exact hC C.length C le_rfl (fun _ => id) fun _ _ _ => mZ
private theorem wV (n : ℕ) (tr : TL) (ht : ∀ e ∈ tr, e.2.1 < n) (C : List ℕ) (r0 : ℕ) :
    ∀ x, (∀ a ∈ x, ∀ s t, subwordOrdinal (sccLang (oV tr a) C s t) < ω ^ (ω ^ (r0 : Ordinal))) →
      ∀ p r, subwordOrdinal (oY (sccLang tr C p r) x) < ω ^ (ω ^ (r0 : Ordinal))
  | [], _, p, r => by
     simpa [show notAbove (sccLang tr C p r) [] = ∅ by ext; simp [notAbove],
      gF] using Ordinal.opow_pos (ω ^ (r0 : Ordinal)) omega0_pos
  | a :: x, hd, p, r => by
    have ht' e (h : e ∈ oV tr a) := ht e (aA.mp h).1
    refine zT (es := tr.filter (Nat.beq ·.2.1 a)) (fun w ⟨hr, hn⟩ => ?_)
     (kR ht' C p r) (hd a aC p r) (fun e h => ht e (aA.mp h).1)
     (fun e _ => kR ht' C p e.1) (fun e _ => qD (fun _ h => h.1) (kR ht C e.2.2 r))
     (fun e _ => hd a aC p e.1)
     fun e _ => wV n tr ht C r0 x (fun b => hd b ∘ aD _) e.2.2 r
    have hf : ∀ {s t u}, RunIn tr C s u t → RunIn (oV tr a) C s u t ∨
     ∃ e ∈ tr.filter (Nat.beq ·.2.1 a), ∃ u1 u2,
       u = u1 ++ e.2.1 :: u2 ∧ RunIn (oV tr a) C s u1 e.1 ∧ RunIn tr C e.2.2 u2 t := by
     intro _ _ _ h; induction h with
     | nil hs => exact Or.inl (.nil hs)
     | @cons s0 b s1 _ u' hs he h' ih =>
       if e : b = a then exact Or.inr ⟨(s0, b, s1), aA.mpr ⟨he, bF.mpr e⟩, [], u', rfl, .nil hs, h'⟩
       else
        exact ih.imp (.cons hs (mem_filter.mpr ⟨he, by simp [sH e]⟩))
          fun ⟨g, m, u1, u2, eu, a1, a2⟩ =>
          ⟨g, m, b :: u1, u2, eu ▸ rfl, .cons hs (mem_filter.mpr ⟨he, by simp [sH e]⟩) a1, a2⟩
    exact (hf hr).imp id fun ⟨e, ha, u1, u2, eu, h1, h2⟩ => bZ.mpr ⟨e, ha, u1, h1, _,
     ⟨[e.2.1], rfl, u2, ⟨u2, ⟨h2, fun s =>
       hn (eu ▸ (fF u1).append ((bF.mp (aA.mp ha).2).symm ▸ s.cons_cons a))⟩,
      [], rfl, jJ u2⟩, rfl⟩, eu.symm⟩

/-- Theorem 2 (SCC Rank Theorem): `subwordOrdinal (sccLang trans K p p') = ω ^ (ω ^ (r - 1))`. -/
theorem subwordOrdinal_sccLang (n q : ℕ) : ∀ {r : ℕ}, 1 ≤ r → ∀ {trans : TransList} {K : List ℕ},
    IsSCC trans K → K.length ≤ q → (∀ e ∈ trans, e.2.1 < n) → sccRank n q trans K = r →
    ∀ {p p' : ℕ}, p ∈ K → p' ∈ K →
      subwordOrdinal (sccLang trans K p p') = ω ^ (ω ^ ((r - 1 : ℕ) : Ordinal)) := by
 suffices go : ∀ r0 (tr : TL) (K : List ℕ), IsSCC tr K → K.length ≤ q →
  (∀ e ∈ tr, e.2.1 < n) → sccRank n q tr K = r0 + 1 → ∀ p p', p ∈ K → p' ∈ K →
  subwordOrdinal (sccLang tr K p p') = ω ^ (ω ^ (r0 : Ordinal)) from
  fun {r} hr {tr} {K} hK hq ht hk {p} {p'} hp hp' => by
   simpa [show r - 1 + 1 = r by omega] using go (r - 1) tr K hK hq ht (by omega) p p' hp hp'
 intro r0; refine Nat.strongRecOn (motive :=
   fun r0 =>
    ∀ (tr : TL) (K : List ℕ), IsSCC tr K → K.length ≤ q → (∀ e ∈ tr,
     e.2.1 < n) → sccRank n q tr K = r0 + 1 → ∀ p p',
      p ∈ K → p' ∈ K →
       subwordOrdinal (sccLang tr K p p') = ω ^ (ω ^ (r0 : Ordinal))) r0 fun r0 ih tr K hK hq ht hk
        p p' hp hp' => aS ?_ ?_
 · refine gZ (kR ht K p p') fun x hx =>
    wV n tr ht K r0 x (fun a ha s t => ?_) p p'
   have ht' : ∀ e ∈ oV tr a, e.2.1 < n := fun e h => ht e (aA.mp h).1
   refine zY n q _ ht' K hK.1 hq r0 (fun u hu nE => ?_) s t
   have hl := eC2 hk a (hx.labels_mem_sccAlpha ht a ha) u hu
   have hp0 : 0 < sccRank n q (oV tr a) (sccIn q (oV tr a) K u) := nZ.mpr nE
   have hc p1 (h1 : p1 ∈ sccIn q (oV tr a) K u) p2 (h2 : p2 ∈ sccIn q (oV tr a) K u) :
    subwordOrdinal (sccLang (oV tr a) (sccIn q (oV tr a) K u) p1 p2) < ω ^ (ω ^ (r0 : Ordinal)) :=
      by
    rw [ih (sccRank n q (oV tr a) (sccIn q (oV tr a) K u) - 1) (by omega) _ _ (wB
      hK.1 hq u).1 ((jU _ K).trans hq) ht' (by omega) _ _ h1 h2]
    exact (cG aX).mpr ((cG aX).mpr (iB.mpr (by omega)))
   have hu' := (eK (trans := oV tr a) hK.1 hq).mpr ⟨hu, ⟨[], .nil hu⟩, ⟨[], .nil hu⟩⟩
   exact ⟨hc u hu' u hu', hc⟩
 · obtain ⟨f, hm, ha⟩ := xRS n q (bM r0) hK hq ht hk hp hp' 0
   simpa using mP (kR ht K p p') _ f hm fun x y l => by simpa using ha x y l [] [] le_rfl

private abbrev sSC := @subwordOrdinal_sccLang
private theorem vG (n : ℕ) : ∀ (S : List ℕ), S.Nodup → (∀ a ∈ S, a < n) →
    sccRank n 1 (S.map (0, ·, 0)) [0] = S.length
  | [], _, _ => sccRank_eq_zero_iff.mpr (by simp [sccAlpha])
  | a :: tl, nD, sN => by
    have ⟨nA, hnd'⟩ := dM.mp nD
    have aL (c : ℕ) : c ∈ sccAlpha n ((a :: tl).map (0, ·, 0)) [0] ↔ c ∈ a :: tl := by
     rw [gP]; exact ⟨fun ⟨_, _, _, _, _, h⟩ => let ⟨b, hb, e⟩ := aF.mp h;
                                               (Prod.mk.inj (Prod.mk.inj e).2).1 ▸ hb, fun h =>
                                                ⟨sN c h, 0, mem_singleton_self 0, 0,
                                                 mem_singleton_self 0, aF.mpr ⟨c, h, rfl⟩⟩⟩
    refine aS ?_ ?_
    · refine (rLA n 1 _ [0]).trans_eq ?_
      rw [← fT (vA ..), ← fT nD]; exact aH Finset.card (Finset.ext fun c => by simp only [dE, aL])
    · rw [rUf, if_neg (by
       rw [Bool.not_eq_true, List.isEmpty_eq_false_iff]; exact ne_nil_of_mem ((aL a).mpr aC))]
      have dR : oV ((a :: tl).map (0, ·, 0)) a = tl.map (0, ·, 0) := by
       simp only [dropLetter, dZ, dK, beq_refl, Bool.not_true, aZ, ↓reduceIte, List.filter_map]
       exact congrArg (List.map _) (filter_eq_self.mpr fun b hb => by
         dsimp; simp [sH fun e : b = a => nA (e ▸ hb)])
      have gE := (mV (fun c => let t' := oV ((a :: tl).map (0, ·, 0)) c
       ([0] : List ℕ).foldl (fun b u => max b (sccRank n 1 t' (sccIn 1 t' [0] u))) 0)
       (sccAlpha n ((a :: tl).map (0, ·, 0)) [0]) 0).2.1 a ((aL a).mpr aC)
      simp only [bU, iU, dR, show sccIn 1 (tl.map (0, ·, 0)) [0] 0 = [0] by
       simp [sccIn, reachIn, reachStep, natMem],
       vG n tl hnd' fun b m => sN b (aD _ m), Nat.zero_max] at gE
      simpa [Nat.add_comm] using Nat.add_le_add_left gE 1

def wordsOver (S : List ℕ) : Set (List ℕ) :=
  { w | ∀ a ∈ w, a ∈ S }

theorem subwordOrdinal_wordsOver {S : List ℕ} (hnd : S.Nodup) (hne : S ≠ []) :
    subwordOrdinal (wordsOver S) = ω ^ (ω ^ ((S.length - 1 : ℕ) : Ordinal)) := by
 let n := S.foldl max 0 + 1; let tr := S.map (0, ·, 0)
 have hS a (h : a ∈ S) : a < n := fY ((mV id S 0).2.1 a h)
 have ht e (h : e ∈ tr) : e.2.1 < n := by obtain ⟨b, hb, rfl⟩ := aF.mp h; exact hS b hb
 rw [show wordsOver S = sccLang tr [0] 0 0 from cZ fun w =>
  ⟨fun hw => by induction w with | nil => exact .nil aC | cons a w ih =>
   exact .cons aC (cU (hw a aC)) (ih fun b m => hw b (aD _ m)),
   fun hr a ha => by
    obtain ⟨_, _, _, _, _, he⟩ := gP.mp (hr.labels_mem_sccAlpha ht a ha)
    obtain ⟨b, hb, ⟨⟩⟩ := aF.mp he; exact hb⟩]
 exact sSC n 1 (lpo hne)
  ⟨dV 0, fun _ h1 _ h2 => by
    cases mem_singleton.mp h1; cases mem_singleton.mp h2; exact ⟨[], .nil aC⟩⟩
  le_rfl ht (vG n S hnd hS) aC aC
private abbrev sWO := @subwordOrdinal_wordsOver

theorem subwordOrdinal_univ (α : Type) [Fintype α] :
    subwordOrdinal (univ : Set (List α)) =
      if Fintype.card α = 0 then 1 else ω ^ (ω ^ ((Fintype.card α - 1 : ℕ) : Ordinal)) := by
 classical
 obtain ⟨e⟩ := Fintype.truncEquivFin α; let n := dN α
 rw [(kV ((Equiv.Set.univ _).trans ((Equiv.listEquivOfEquiv e).trans (Equiv.Set.univ _).symm))
  fun u v => ⟨fun h => h.map e, fun h => by
    obtain ⟨z, hz, he⟩ := iZ.mp h; rwa [show z = u.1 from dU.mpr e.injective he.symm] at hz⟩),
  show (univ : Set (List (Fin n))) = toFinLang n (wordsOver (range n)) by
    ext; simp [toFinLang, wordsOver, List.mem_range],
  ← oG (L := wordsOver (List.range n)) fun _ h a m => aM.mp (h a m)]
 rcases Nat.eq_zero_or_pos n with h0 | hp
 · have h1 : wordsOver [] = {[]} := cZ fun w => by
     cases w with | nil => simp [wordsOver] | cons a => exact ⟨(nomatch · a aC), (nomatch ·)⟩
   dsimp only [n, dN] at h0 ⊢; rw [h0, if_pos rfl, List.range_zero, h1, gV]
 · simp [n, hp.ne', subwordOrdinal_wordsOver nodup_range (ne_nil_of_length_pos (by simpa))]

def natSub (S T : List ℕ) : Bool := S.all fun a => natMem a T
private theorem nM {S T : List ℕ} : natSub S T = true ↔ ∀ a ∈ S, a ∈ T := by
 simp [natSub, List.all_eq_true, eH]
private theorem sQ {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
 cases hb : Nat.blt a b with | false => rfl | true => exact (h (aW.mp hb)).elim
private theorem uF {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
 cases hb : Nat.ble a b with | false => rfl | true => exact (h (aU.mp hb)).elim

/-! ## Section 4. Condensed Chains and the Forest-Greedy-Clique Law (Theorem 3) -/

abbrev ChainAtom : Type := ℕ ⊕ (List ℕ × ℕ × ℕ)
private abbrev CA := ChainAtom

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
private theorem wQ (n : ℕ) (tr : TL) : ∀ A : CA, (atomAlpha n tr A).Nodup
  | inl c => dV c
  | inr (K, _, _) => vA n tr K
private theorem eA7 {n q : ℕ} {tr : TL} {A : CA} :
    atomRank n q tr A ≤ n := by
 cases A with
 | inl _ => exact bX n
 | inr x =>
   exact le_trans (rLA n q tr x.1) (sS n tr x.1)
private theorem xS {A : Type*} :
    ∀ (Ls1 Ls2 : List (Set (List A))),
      langConcat (Ls1 ++ Ls2) = oX (langConcat Ls1) (langConcat Ls2)
  | [], Ls2 => by simp [langConcat, oX, langAppend]
  | L :: Ls1, Ls2 => by
    ext w
    simp only [iE, langConcat, xS Ls1 Ls2, langAppend]; constructor
    · rintro ⟨u, hu, z, ⟨v1, h0, v2, h1, rfl⟩, rfl⟩
      exact ⟨u ++ v1, ⟨u, hu, v1, h0, rfl⟩, v2, h1, aJ u v1 v2⟩
    · rintro ⟨z, ⟨u, hu, v1, h0, rfl⟩, v2, h1, rfl⟩
      exact ⟨u, hu, v1 ++ v2, ⟨v1, h0, v2, h1, rfl⟩, (aJ u v1 v2).symm⟩
private theorem kN (tr : TL) (P1 P2 : Chain) :
    chainLang tr (P1 ++ P2) = oX (chainLang tr P1) (chainLang tr P2) := by
 simp [chainLang, map_append, xS]
private theorem eB2 {n q : ℕ} {tr : TL} (tN : ∀ e ∈ tr, e.2.1 < n)
    {A : CA} (hA : chainValid n q tr [A]) : oZ (atomLang tr A) := by
 cases A with
 | inl c =>
   have hc : c < n := hA (inl c) aC; exact ⟨n, fun w hw a ha => by
    rw [cX.mp hw] at ha
    rcases bC.mp ha with rfl; exact hc⟩
 | inr x => exact kR tN x.1 x.2.1 x.2.2
private theorem gM {n q : ℕ} {tr : TL} (tN : ∀ e ∈ tr, e.2.1 < n)
    {P : Chain} (hP : chainValid n q tr P) : oZ (chainLang tr P) := by
 refine qB fun L hL => ?_
 obtain ⟨A, hA, rfl⟩ := aF.mp hL; exact eB2 (q := q) tN fun B hB => by
  rcases bC.mp hB with rfl; exact hP B hA
private theorem tW {n : ℕ} {tr : TL} (tN : ∀ e ∈ tr, e.2.1 < n)
    {K : List ℕ} (hK : IsSCC tr K) {p p' : ℕ} (hp : p ∈ K) (hp' : p' ∈ K) :
    downClosure (sccLang tr K p p') = wordsOver (sccAlpha n tr K) := by
 ext w; constructor
 · rintro ⟨v, hv, hwv⟩ a ha; exact hv.labels_mem_sccAlpha tN a (hwv.subset ha)
 · intro hw
   induction w generalizing p with
   | nil =>
     obtain ⟨v, hv⟩ := hK.2 p hp p' hp'; exact ⟨v, hv, fF v⟩
   | cons a ws ih =>
     have ha : a ∈ sccAlpha n tr K := hw a aC; obtain ⟨_, s, hs, t, ht, he⟩ := gP.mp ha
     obtain ⟨u, hu⟩ := hK.2 p hp s hs; obtain ⟨v, hv, hS⟩ := ih ht fun b hb => hw b (aD _ hb)
     refine ⟨u ++ a :: v, hu.append (RunIn.cons hs he hv), ?_⟩
     simpa using (nil_sublist u).append (hS.cons_cons a)
private theorem nW {n : ℕ} {tr : TL} (tN : ∀ e ∈ tr, e.2.1 < n)
    {K : List ℕ} (hK : IsSCC tr K) {p p' : ℕ} (hp : p ∈ K) (hp' : p' ∈ K) :
    ∃ v ∈ sccLang tr K p p', ∀ a ∈ sccAlpha n tr K, a ∈ v := by
 have hM : sccAlpha n tr K ∈ downClosure (sccLang tr K p p') := by
  rw [tW tN hK hp hp']; exact fun _ h => h
 obtain ⟨v, hv, hS⟩ := hM; exact ⟨v, hv, fun a ha => hS.subset ha⟩
private theorem mW {n : ℕ} {tr : TL} (tN : ∀ e ∈ tr, e.2.1 < n) :
    ∀ (A : CA) {w : List ℕ}, w ∈ atomLang tr A → w ∈ wordsOver (atomAlpha n tr A)
  | inl c, w, hw => by
    rw [cX.mp hw]; exact fun a ha => ha
  | inr (K, p, p'), w, hw => fun a ha => hw.labels_mem_sccAlpha tN a ha

def chainAlpha (al : ChainAtom → List ℕ) (P : Chain) : List ℕ := P.flatMap al

def intervalAlpha (al : ChainAtom → List ℕ) (P : Chain) (lo hi : ℕ) : List ℕ :=
  ((P.drop lo).take (hi + 1 - lo)).flatMap al
private theorem qL {al : CA → List ℕ} {P : Chain} {a : ℕ} :
    a ∈ chainAlpha al P ↔ ∃ m : ℕ, ∃ hm : m < P.length, a ∈ al P[m] := by
 simp only [chainAlpha, aQ]; constructor
 · rintro ⟨A, hA, ha⟩; obtain ⟨⟨m, hm⟩, rfl⟩ := get_of_mem hA; exact ⟨m, hm, ha⟩
 · rintro ⟨m, hm, ha⟩; exact ⟨P[m], bP hm, ha⟩
private theorem eU {al : CA → List ℕ} {P : Chain} {lo hi a : ℕ} :
    a ∈ intervalAlpha al P lo hi ↔
      ∃ m : ℕ, ∃ hm : m < P.length, lo ≤ m ∧ m ≤ hi ∧ a ∈ al P[m] := by
 simp only [intervalAlpha, aQ]; constructor
 · rintro ⟨A, hA, ha⟩; obtain ⟨k, hk, rfl⟩ := getElem_of_mem hA; simp only [jK, lN] at hk
   have lT : lo + k < P.length := by omega
   refine ⟨lo + k, lT, by omega, by omega, ?_⟩
   simpa [getElem_take, getElem_drop] using ha
 · rintro ⟨m, hm, lO, hhi, ha⟩
   let S := (P.drop lo).take (hi + 1 - lo)
   have hk : m - lo < S.length := by
    simp only [S, jK, lN]; omega
   have gG : S[m - lo] = P[m] := by
    simp only [S, getElem_take, getElem_drop]; congr 1; omega
   exact ⟨P[m], gG ▸ bP hk, ha⟩
private theorem uM {n : ℕ} {tr : TL} (tN : ∀ e ∈ tr, e.2.1 < n) :
    ∀ (P : Chain) {w : List ℕ}, w ∈ chainLang tr P →
      w ∈ wordsOver (chainAlpha (atomAlpha n tr) P)
  | [], w, hw => by
    rw [cX.mp hw]; intro a ha; cases ha
  | A :: P, w, hw => by
    obtain ⟨u, hu, v, hv, rfl⟩ := hw; intro a ha; simp only [chainAlpha, flatMap_cons, aP]
    rcases aP.mp ha with hau | aV
    · exact Or.inl (mW tN A hu a hau)
    · exact Or.inr (uM tN P hv a aV)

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
    (i j : ℕ) : chainIndepAt al rk P i j = chainIndepAt al rk P j i := by
 simp only [chainIndepAt, Nat.min_comm i j, Nat.max_comm i j]
private abbrev rS := @chainIndepAt_symm
private theorem wU (al : CA → List ℕ) (rk : CA → ℕ) (P : Chain)
    (i : ℕ) : chainIndepAt al rk P i i = false := by
 simp [chainIndepAt]

theorem chainIndepAt_lt_iff {al : ChainAtom → List ℕ} {rk : ChainAtom → ℕ} {P : Chain}
    {i j : ℕ} (hij : i < j) (hj : j < P.length) :
    chainIndepAt al rk P i j = true ↔
      let U := intervalAlpha al P i j; let h := hij.trans hj
      (rk P[j] < rk (P[i]'h) → ¬ ∀ a ∈ U, a ∈ al (P[i]'h)) ∧
      (rk (P[i]'h) < rk P[j] → ¬ ∀ a ∈ U, a ∈ al P[j]) ∧
      (rk (P[i]'h) = rk P[j] → ¬ ((∀ a ∈ U, a ∈ al (P[i]'h)) ∧ (∀ a ∈ U, a ∈ al P[j]))) := by
 have hi : i < P.length := lt_trans hij hj; have mN : min i j = i := min_eq_left (le_of_lt hij)
 have mX : max i j = j := max_eq_right (le_of_lt hij); have nE : Nat.beq i j = false := by
  cases h : Nat.beq i j with
  | false => rfl
  | true => exact absurd (bF.mp h) (LT.lt.ne hij)
 simp only [chainIndepAt, mN, mX, nE, aZ, ↓reduceIte, aK hi, aK hj]
 rcases fU (rk P[i]) (rk P[j]) with lT | eQ | gT
 · have h1 : Nat.blt (rk P[j]) (rk P[i]) = false := sQ (by omega)
   have h2 : Nat.blt (rk P[i]) (rk P[j]) = true := aW.mpr lT
   simp only [h1, h2, aZ, ↓reduceIte, Bool.not_eq_true', ← Bool.not_eq_true, nM]
   exact ⟨fun h => ⟨fun h' => by omega, fun _ => h, fun h' => by omega⟩, fun h => h.2.1 lT⟩
 · have h1 : Nat.blt (rk P[j]) (rk P[i]) = false := sQ (by omega)
   have h2 : Nat.blt (rk P[i]) (rk P[j]) = false := sQ (by omega)
   simp only [h1, h2, aZ, ↓reduceIte, Bool.not_eq_true', ← Bool.not_eq_true, aY, nM]
   exact ⟨fun h => ⟨fun h' => by omega, fun h' => by omega, fun _ => h⟩, fun h => h.2.2 eQ⟩
 · have h1 : Nat.blt (rk P[j]) (rk P[i]) = true := aW.mpr gT
   simp only [h1, ↓reduceIte, Bool.not_eq_true', ← Bool.not_eq_true, nM]
   exact ⟨fun h => ⟨fun _ => h, fun h' => by omega, fun h' => by omega⟩, fun h => h.1 gT⟩
private abbrev rN := @chainIndepAt_lt_iff
private theorem xL (al : CA → List ℕ) (rk : CA → ℕ) (P : Chain)
    (off len : ℕ) (hL : off + len ≤ P.length) {i j : ℕ} (hi : i < len) (hj : j < len) :
    chainIndepAt al rk ((P.drop off).take len) i j = chainIndepAt al rk P (off + i) (off + j) := by
 have lT {a b} (h0 : a < b) (hb : b < len) :
  chainIndepAt al rk ((P.drop off).take len) a b = chainIndepAt al rk P (off + a) (off + b) := by
  have hU : intervalAlpha al ((P.drop off).take len) a b = intervalAlpha al P (off + a) (off + b) :=
   congrArg (flatMap al) (ext_getElem (by simp; omega) fun k _ _ => by simp; congr 1; omega)
  simp [chainIndepAt, min_eq_left h0.le, max_eq_right h0.le, sH h0.ne,
   sH (show off + a ≠ off + b by omega), show a < P.length - off by omega,
   show b < P.length - off by
     omega, show off + a < P.length by omega, show off + b < P.length by omega,
   h0.trans hb, hb, hU]
 rcases fU i j with h | rfl | h
 · exact lT h hj
 · simp [wU]
 · rw [rS, lT h hi, rS]

def indexSetExp (rk : ChainAtom → ℕ) (P : Chain) (J : List ℕ) : ExpPoly := J.foldl (fun acc i =>
    match P[i]? with
    | some A => if Nat.blt 0 (rk A) then expPolyInsert (rk A - 1) 1 acc else acc
    | none => acc) []
private abbrev oU := indexSetExp
private def uB (rk : CA → ℕ) (P : Chain) (acc : EP) (i : ℕ) : EP :=
  match P[i]? with
  | some A => if Nat.blt 0 (rk A) then oW (rk A - 1) 1 acc else acc
  | none => acc
private theorem vF (rk : CA → ℕ) (P : Chain) :
    ∀ (J : List ℕ) {acc : EP}, expPolyNormal acc →
      expPolyNormal (J.foldl (uB rk P) acc)
  | [], _, h => h
  | i :: J, acc, h => vF rk P J (by
    dsimp only [uB]
    cases P[i]? with
    | none => exact h
    | some A => by_cases hb : Nat.blt 0 (rk A) = true <;> simp [hb, h, mT])
private theorem eZ (rk : CA → ℕ) (P : Chain) (J : List ℕ) : expPolyNormal (oU rk P J) :=
 vF rk P J trivial
private theorem tV (rk : CA → ℕ) (P : Chain) :
    ∀ (J : List ℕ) {acc : EP}, expPolyNormal acc →
      evalExpPoly (J.foldl (uB rk P) acc) = ordNAdd (evalExpPoly acc) (evalExpPoly (oU rk P J))
  | [], acc, _ => by simp [indexSetExp, evalExpPoly, kK]
  | i :: J, acc, hA => by
    have hT : ∀ {q : EP}, expPolyNormal q →
     expPolyNormal (uB rk P q i) ∧ evalExpPoly (uB rk P q i) =
       ordNAdd (evalExpPoly q) (evalExpPoly (uB rk P [] i)) := by
     intro q hq; dsimp only [uB]
     cases P[i]? with
     | none => exact ⟨hq, by simp [evalExpPoly, kK]⟩
     | some A =>
       dsimp only; by_cases hb : Nat.blt 0 (rk A) = true
       · simp only [hb, ↓reduceIte]; refine ⟨mT hq, ?_⟩
         rw [mF _ _ hq, mF _ _ (show expPolyNormal [] from trivial)]
         simp [evalExpPoly, ordNAdd_comm, kG]
       · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact ⟨hq, by simp [evalExpPoly, kK]⟩
    have h1 := hT hA; have h0 := hT (show expPolyNormal [] from trivial)
    change evalExpPoly (J.foldl (uB rk P) (uB rk P acc i)) =
     ordNAdd (evalExpPoly acc) (evalExpPoly (J.foldl (uB rk P) (uB rk P [] i)))
    rw [tV rk P J h1.1, tV rk P J h0.1, h1.2, h0.2]; simp [evalExpPoly, ordNAdd_assoc]
private theorem kH (rk : CA → ℕ) (P : Chain) (J1 J2 : List ℕ) :
    evalExpPoly (oU rk P (J1 ++ J2)) =
      ordNAdd (evalExpPoly (oU rk P J1)) (evalExpPoly (oU rk P J2)) := by
 change evalExpPoly ((J1 ++ J2).foldl (uB rk P) []) = _; rw [fV]; exact tV rk P J2 (eZ rk P J1)
private theorem gC (rk : CA → ℕ) (P : Chain) (i : ℕ) (J : List ℕ) : evalExpPoly (oU rk P (i :: J)) =
 ordNAdd (evalExpPoly (oU rk P [i])) (evalExpPoly (oU rk P J)) := kH rk P [i] J
private theorem gK (rk : CA → ℕ) (P : Chain) :
    ∀ {J1 J2 : List ℕ}, J1.Nodup → J2.Nodup → (∀ i, i ∈ J1 ↔ i ∈ J2) →
      evalExpPoly (oU rk P J1) = evalExpPoly (oU rk P J2)
  | [], J2, _, _, h => by
    cases J2 with
    | nil => rfl
    | cons j _ => exact absurd ((h j).mpr aC) bK
  | i :: J1, J2, h1, h2, h => by
    obtain ⟨n1, h4⟩ := dM.mp h1; have hi2 : i ∈ J2 := (h i).mp aC
    obtain ⟨L, R, rfl⟩ := append_of_mem hi2; have h0 : (L ++ R).Nodup := h2.sublist (by simp)
    have h3 : i ∉ L ++ R := by
     have := nodup_middle.mp h2; exact (dM.mp this).1
    have eX : ∀ x, x ∈ J1 ↔ x ∈ L ++ R := fun x => by
     by_cases hxi : x = i
     · subst hxi; exact ⟨fun hx => absurd hx n1, fun hx => absurd hx h3⟩
     · have hx := h x; simp only [aE, aP, hxi, false_or] at hx ⊢; exact hx
    rw [gC, gK rk P h4 h0 eX, kH, kH rk P L (i :: R), gC rk P i R]
    rw [← oN, oP (evalExpPoly (indexSetExp rk P [i])), oN]
private theorem kZ (rk : CA → ℕ) (P : Chain) (off len : ℕ)
    (hL : off + len ≤ P.length) :
    ∀ (J : List ℕ), (∀ i ∈ J, i < len) → evalExpPoly (oU rk ((P.drop off).take len) J) =
        evalExpPoly (oU rk P (J.map (off + ·)))
  | [], _ => rfl
  | i :: J, hJ => by
    have hi : i < len := hJ i aC; have h0 : oU rk ((P.drop off).take len) [i] =
     oU rk P [off + i] := by
     have hiS : i < ((P.drop off).take len).length := by
      simp only [jK, lN]; omega
     simp [indexSetExp, getElem?_eq_getElem hiS,
      aK (show off + i < P.length by omega),
      getElem_take, getElem_drop]
    rw [dZ, gC, gC rk P (off + i), h0, kZ rk P off len hL J (fun k hk => hJ k (aD _ hk))]
private theorem zE (d c r : ℕ) {p : EP} (hp : expPolyNormal p) :
    evalExpPoly (expPolyGe (oW d c p) r) =
      if r ≤ d then ordNAdd (ω ^ (d : Ordinal.{0}) * (c : Ordinal.{0}))
        (evalExpPoly (expPolyGe p r))
      else evalExpPoly (expPolyGe p r) := by
 have eQ : expPolyGe (oW d c p) r =
  if r ≤ d then oW d c (expPolyGe p r) else expPolyGe p r := by
  by_cases hc : c = 0
  · subst hc; have h0 : ∀ q : EP, oW d 0 q = q := fun q => by cases q <;> rfl
    rw [h0]; split_ifs <;> simp [h0]
  · have h4 : ∀ a q, oW d c (a :: q) =
     if Nat.blt a.1 d then (d, c) :: a :: q
     else if Nat.beq a.1 d then (a.1, a.2 + c) :: q
     else a :: oW d c q := fun ⟨d', c'⟩ q => by
     simp only [expPolyInsert, hc, ↓reduceIte]; by_cases h1 : d' < d
     · simp [h1, blt_eq.mpr h1]
     · by_cases h2 : d' = d
       · subst h2; simp [sQ (lt_irrefl _)]
       · simp [h1, Ne.symm h2, sQ h1, sH h2]
    have h3 : expPolyInsert d c [] = [(d, c)] := by simp [expPolyInsert, hc]
    induction p with
    | nil =>
      dsimp only [oW]; rw [h3]; simp only [expPolyGe, dK, filter_nil]; by_cases hr : r ≤ d
      · rw [if_pos hr, if_pos (aU.mpr hr), h3]
      · simp only [if_neg hr, uF hr, aZ, ↓reduceIte]
    | cons a rT ih =>
      rcases a with ⟨d', c'⟩
      obtain ⟨_, hR, aL⟩ := eE.mp hp; rw [h4]
      rcases fU d' d with lT | rfl | gT
      · rw [if_pos (aW.mpr lT)]; by_cases hr : r ≤ d
        · rw [if_pos hr, expPolyGe, dK, if_pos (aU.mpr hr)]; by_cases hr' : r ≤ d'
          · simp only [expPolyGe, dK, if_pos (aU.mpr hr'), h4, if_pos (aW.mpr lT)]
          · have nL : rT.filter (fun x => Nat.ble r x.1) = [] :=
             filter_eq_nil_iff.mpr fun x hx => by
              have := aL x hx; simp [uF (show ¬ r ≤ x.1 by omega)]
            simp only [expPolyGe, dK, uF hr', aZ, ↓reduceIte, nL, h3]
        · simp only [if_neg hr, expPolyGe, dK, uF hr,
           uF (show ¬ r ≤ d' by omega), aZ, ↓reduceIte]
      · rw [if_neg (by simp [sQ (lt_irrefl d')]), if_pos (beq_eq.mpr rfl)]; by_cases hr : r ≤ d'
        · simp only [if_pos hr, expPolyGe, dK, aU.mpr hr, ↓reduceIte,
           h4, sQ (lt_irrefl d'), aZ, bF.mpr rfl]
        · simp only [if_neg hr, expPolyGe, dK, uF hr, aZ, ↓reduceIte]
      · rw [if_neg (by simp [sQ (show ¬ d' < d by omega)]),
         if_neg (by simp [sH (show d' ≠ d by omega)])]
        simp only [expPolyGe, dK]; have hC := ih hR; simp only [expPolyGe] at hC; rw [hC]
        by_cases hr : r ≤ d
        · simp only [if_pos hr, aU.mpr (show r ≤ d' by omega), ↓reduceIte, h4,
           sQ (show ¬ d' < d by omega), sH (show d' ≠ d by omega),
           aZ]
        · simp only [if_neg hr]
 rw [eQ]
 split_ifs with hr
 · exact mF d c (kY r hp)
 · rfl
private theorem wW (r : ℕ) {p q : EP}
    (hp : expPolyNormal p) (hq : expPolyNormal q) :
    evalExpPoly (expPolyGe (expPolyNAdd p q) r) =
      ordNAdd (evalExpPoly (expPolyGe p r)) (evalExpPoly (expPolyGe q r)) := by
 unfold expPolyNAdd
 induction q generalizing p with
 | nil => simp [expPolyGe, evalExpPoly, kK]
 | cons a rT ih =>
   rcases a with ⟨d, c⟩
   obtain ⟨_, hR, aL⟩ := eE.mp hq; rw [bU, ih (mT hp) hR, zE d c r hp]; simp only [expPolyGe, dK]
   by_cases hr : r ≤ d
   · simp only [hr, aU.mpr hr, ↓reduceIte, evalExpPoly]
     have lT : evalExpPoly (expPolyGe rT r) < ω ^ (d : Ordinal.{0}) :=
      gB (kY r hR) fun t ht =>
       aL t (mem_of_mem_filter ht)
     have hlt' : evalExpPoly (rT.filter fun x => r.ble x.1) < ω ^ (d : Ordinal.{0}) := lT
     rw [← eJ c hlt', ← oN, oP (evalExpPoly (p.filter fun x => r.ble x.1))
       (ω ^ (d : Ordinal.{0}) * (c : Ordinal.{0}))]
   · simp only [hr, uF hr, aZ, ↓reduceIte]
private theorem zZ (r : ℕ) {p q : EP} (hp : expPolyNormal p) (hq : expPolyNormal q)
    (lE : evalExpPoly p ≤ evalExpPoly q) : evalExpPoly (expPolyGe p r) ≤ evalExpPoly (expPolyGe q r)
      := by
 have hm : ∀ {x}, expPolyNormal x → (∀ t ∈ x, r ≤ t.1) → ∃ u,
   evalExpPoly x = ω ^ (r : Ordinal) * u := fun {x} => by
  induction x with
  | nil => exact fun _ _ => ⟨0, by simp [evalExpPoly]⟩
  | cons pc rs ir =>
    rcases pc with ⟨d, c⟩; intro hx ha; obtain ⟨u, hu⟩ := ir (eE.mp hx).2.1 fun t m => ha t (aD _ m)
    have := ha (d, c) aC; exact ⟨ω ^ ((d - r : ℕ) : Ordinal) * c + u, by
     have hd :=
       ha (d, c) aC; rw [evalExpPoly, hu, mul_add, ← mul_assoc, ← opow_add, ← Nat.cast_add,
        show r + (d - r) = d by omega]⟩
 obtain ⟨lp, hlp, ep⟩ := tJ r hp; obtain ⟨lq, hlq, eq⟩ := tJ r hq
 obtain ⟨up, h0⟩ := hm (kY r hp) fun _ h => aU.mp (aA.mp h).2
 obtain ⟨uq, h1⟩ := hm (kY r hq) fun _ h => aU.mp (aA.mp h).2
 exact fG fun hg => not_le_of_gt (eq ▸ ep ▸ h1 ▸ h0 ▸ ((add_lt_add_right hlq _).trans_le
  (by rw [← dG]; exact mul_le_mul_right (Order.add_one_le_of_lt (fB fun h =>
   not_le_of_gt (h0 ▸ h1 ▸ hg) (mul_le_mul_right h _))) _)).trans_le lF) lE
private theorem mU (rk : CA → ℕ) (P : Chain) {R : ℕ} (hR : 1 ≤ R) :
    ∀ J, evalExpPoly (oU rk P (J.filter fun i =>
      match P[i]? with | some A => R.ble (rk A) | none => false)) =
      evalExpPoly (expPolyGe (oU rk P J) (R - 1))
  | [] => rfl
  | i :: J => by
    rw [dK, sW (eZ ..) (mG (eZ ..)) ((gC ..).trans (tQ (eZ ..) (eZ ..)).symm), wW _ (eZ ..) (eZ ..),
     ← mU rk P hR J]
    cases h : P[i]? with
    | none => simp [indexSetExp, h, expPolyGe, evalExpPoly, kG]
    | some A =>
      by_cases hA : R ≤ rk A
      · rw [if_pos (aU.mpr hA), gC]; congr 1
        have h0 : 0 < rk A := fH hR hA; have r1 : R - 1 ≤ rk A - 1 := Nat.sub_le_sub_right hA 1
        simp [indexSetExp, h, h0, r1, expPolyInsert, expPolyGe, ble_eq]
      · have h1 : ¬ R ≤ rk A := hA; by_cases h0 : 0 < rk A
        · have hnr : ¬ R - 1 ≤ rk A - 1 := by omega
          simp [h, h1, h0, hnr, ble_eq, indexSetExp, expPolyInsert, expPolyGe, evalExpPoly, kG]
        · simp [h, h1, h0, ble_eq, indexSetExp, expPolyGe, evalExpPoly, kG]

def greedyRankPass (al : ChainAtom → List ℕ) (rk : ChainAtom → ℕ) (P : Chain)
    (kept : List ℕ) (r : ℕ) : List ℕ :=
  (List.range P.length).foldl (fun acc i =>
    match P[i]? with
    | some A =>
      if Nat.beq (rk A) r && acc.all (fun j => chainIndepAt al rk P i j) then acc ++ [i]
      else acc
    | none => acc) kept
private abbrev rF := greedyRankPass

def chainGreedyFrom (top lo : ℕ) (al : ChainAtom → List ℕ) (rk : ChainAtom → ℕ)
    (P : Chain) : List ℕ :=
  ((List.range (top + 1 - lo)).reverse.map (· + lo)).foldl (greedyRankPass al rk P) []
private abbrev rD := chainGreedyFrom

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
private abbrev rE := splitAtIndicesAux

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
private abbrev rC := chainForestAux

def chainForestExp (n q : ℕ) (tr : TransList) (P : Chain) : ExpPoly :=
  chainForestAux (atomAlpha n tr) (atomRank n q tr) P.length P
private theorem gJ (al : CA → List ℕ) (rk : CA → ℕ) :
    ∀ m (P : Chain), P.length ≤ m → ∀ f1 f2, m ≤ f1 → m ≤ f2 → rC al rk f1 P = rC al rk f2 P
  | 0, P, hP, f1, f2, _, _ => by obtain rfl := dD (Nat.le_zero.mp hP); cases f1 <;> cases f2 <;> rfl
  | m + 1, P, hP, f1 + 1, f2 + 1, h1, h2 => by
    have ih Q (hQ : Q.length ≤ m) := gJ al rk m Q hQ f1 f2 (by omega) (by omega)
    simp only [chainForestAux]; split_ifs with hs sP
    · rfl
    · have lT : ∀ (js : List ℕ) (c : ℕ), (∀ j ∈ js, j < P.length) → 0 < c ∨ js ≠ [] →
       ∀ g ∈ rE P c js, g.2.length ≤ m := by
       intro js; induction js with
       | nil => intro c _ hp g h; obtain rfl := List.mem_singleton.mp h; have :=
          hp.resolve_right (· rfl); simp; omega
       | cons j js ij =>
         intro c hj _ g h; rcases aE.mp h with rfl | h
         · have := hj j mem_cons_self; simp; omega
         · exact ij (j + 1) (fun k hk => hj k (aD _ hk)) (Or.inl (bM j)) g h
      refine aH (fun x => oW _ 1 (expPolyGe x _)) ?_
      have gL := lT _ 0 (fun i hi => aM.mp (aA.mp (aA.mp hi).1).1)
       (Or.inr fun h => by rw [h] at sP; cases sP)
      change foldl _ [] (rE P 0 _) = foldl _ [] (rE P 0 _)
      generalize rE P 0 _ = gs at gL ⊢; generalize ([] : EP) = a
      induction gs generalizing a with
      | nil => rfl
      | cons g gs ig => dsimp only [rC] at ih; simp only [bU]; rw [ih g.2 (gL g aC), ig (gL · ∘ aD
        _)]
    · have mQ : ((range (P.length - 1)).map (· + 1)).map (fun s =>
       expPolyNAdd (rC al rk f1 (P.take s)) (rC al rk f1 (P.drop s))) =
       ((range (P.length - 1)).map (· + 1)).map (fun s =>
         expPolyNAdd (rC al rk f2 (P.take s)) (rC al rk f2 (P.drop s))) := jV fun s hs => by
       obtain ⟨k, hk, rfl⟩ := aF.mp hs; have := aM.mp hk
       rw [ih _ (by simp; omega), ih _ (by simp; omega)]
      rw [mQ]
private theorem eP (al : CA → List ℕ) (rk : CA → ℕ) :
    ∀ f P, expPolyNormal (rC al rk f P)
  | 0, _ => ⟨⟩
  | f + 1, P => by
    unfold rC chainForestAux; dsimp only; split_ifs
    · exact ⟨⟩
    · refine mT (kY _ ?_)
      let rec gfn : ∀ gs {a}, expPolyNormal a → expPolyNormal (foldl (fun a (g : ℕ × Chain) =>
        expPolyNAdd a (rC al rk f g.2)) a gs)
       | [], _, h => h | _ :: gs, _, h => gfn gs (mG h)
      exact gfn _ ⟨⟩
    · have hc x (h : x ∈ List.map (fun s =>
       expPolyNAdd (rC al rk f (P.take s)) (rC al rk f (P.drop s))) ((List.range (P.length - 1)).map
        (· + 1))) : expPolyNormal x := by
       obtain ⟨_, _, rfl⟩ := aF.mp h; exact mG (eP al rk f _)
      generalize List.map (fun s =>
        expPolyNAdd ..) _ = cs at hc; rcases cs with _ | ⟨x, xs⟩; · exact ⟨⟩
      let rec hm : ∀ (ys : List EP) {b}, expPolyNormal b → (∀ y ∈ ys,
        expPolyNormal y) → expPolyNormal (ys.foldl (fun b y => if expPolyLt y b then y else b) b)
       | [], _, h, _ => h | y :: ys, _, h, g => hm ys (by
                            dsimp only; split_ifs <;> [exact g y mem_cons_self; exact h]) fun z =>
                             g z ∘ mem_cons_of_mem _
      exact hm xs (hc x aC) fun z => hc z ∘ aD _
private theorem wH (n q : ℕ) (tr : TL) (P : Chain) : expPolyNormal (chainForestExp n q tr P) :=
 eP _ _ _ _
private theorem nY (n q : ℕ) (tr : TL) (P : Chain) : expPolyNormal (chainGreedyExp n q tr P) :=
 eZ _ _ _
private theorem wG (n q : ℕ) (tr : TL) (P : Chain) :
    expPolyNormal (chainCliqueExp n q tr P) := by
 have mX : ∀ (Js : List (List ℕ)) {b : EP}, expPolyNormal b →
  expPolyNormal (Js.foldl (fun best J =>
   if expPolyLt best (oU (atomRank n q tr) P J) then
    oU (atomRank n q tr) P J
   else best) b) := by
  intro Js; induction Js with
  | nil => intro _ hb; exact hb
  | cons J Js ih =>
    intro b hb; refine ih ?_
    by_cases hl : expPolyLt b (oU (atomRank n q tr) P J) = true <;>
     simp [hl, hb, eZ]
 exact mX _ trivial
private theorem eA1 (al : CA → List ℕ) (rk : CA → ℕ)
    (P : Chain) (r : ℕ) (kp : List ℕ) (nD : kp.Nodup)
    (bD : ∀ k ∈ kp, ∃ hk : k < P.length, r < rk P[k])
    (hI : ∀ k1 ∈ kp, ∀ k2 ∈ kp, k1 ≠ k2 → chainIndepAt al rk P k1 k2 = true) :
    let h0 := rF al rk P kp r
    h0.Nodup ∧ (∀ k ∈ h0, ∃ hk : k < P.length, r ≤ rk P[k]) ∧
    (∀ k1 ∈ h0, ∀ k2 ∈ h0, k1 ≠ k2 → chainIndepAt al rk P k1 k2 = true) ∧
    (∀ k ∈ kp, k ∈ h0) ∧
    (∀ i (hi : i < P.length), rk P[i] = r → (i ∈ h0 ↔ ∀ k ∈ h0,
      (∃ hk : k < P.length, r < rk P[k] ∨ rk P[k] = r ∧ k < i) → chainIndepAt al rk P i k = true)) ∧
    (∀ k ∈ h0, k ∉ kp → ∃ hk : k < P.length, rk P[k] = r) := by
 let st (h6 : List ℕ) (i : ℕ) := match P[i]? with
  | some A => if Nat.beq (rk A) r && h6.all (chainIndepAt al rk P i) then h6 ++ [i] else h6
  | none => h6
 have hf : ∀ m ≤ P.length, let h0 := (List.range m).foldl st kp
  h0.Nodup ∧ (∀ k ∈ h0, ∃ hk : k < P.length, r < rk P[k] ∨ rk P[k] = r ∧ k < m) ∧
  (∀ k1 ∈ h0, ∀ k2 ∈ h0, k1 ≠ k2 → chainIndepAt al rk P k1 k2 = true) ∧
  (∀ k, k ∈ kp ↔ k ∈ h0 ∧ ∃ hk : k < P.length, r < rk P[k]) ∧
  (∀ i < m, ∀ (hi : i < P.length), rk P[i] = r → (i ∈ h0 ↔ ∀ k ∈ h0,
   (∃ hk : k < P.length, r < rk P[k] ∨ rk P[k] = r ∧ k < i) →
    chainIndepAt al rk P i k = true)) := fun m => by
  induction m with
  | zero => exact fun _ => ⟨nD, fun k h => let ⟨a, b⟩ := bD k h; ⟨a, Or.inl b⟩, hI,
     fun k => ⟨fun h => ⟨h, bD k h⟩, And.left⟩, fun _ h => (not_lt_zero _ h).elim⟩
  | succ m ih =>
    intro hm; obtain ⟨g1, h7, g2, g3, g4⟩ := ih (le_of_succ_le hm)
    let pr := (List.range m).foldl st kp
    have g5 : rk P[m] = r → m ∉ pr := fun _ h => by rcases h7 m h with ⟨_, _ | ⟨_, _⟩⟩ <;> omega
    have hnx : (List.range (m + 1)).foldl st kp =
     if Nat.beq (rk P[m]) r && pr.all (chainIndepAt al rk P m) then pr ++ [m] else pr := by
     rw [List.range_succ, foldl_append]; simp [st, pr, getElem?_eq_getElem hm]
    dsimp only; rw [hnx]
    by_cases hc : (Nat.beq (rk P[m]) r && pr.all (chainIndepAt al rk P m)) = true
    · rw [if_pos hc]; obtain ⟨rM, h9⟩ := by
       simpa only [Bool.and_eq_true, beq_eq, List.all_eq_true] using hc
      refine ⟨nodup_append.mpr ⟨g1, dV m,
       fun _ hx _ hy e => g5 (by omega) ((bC.mp hy ▸ e) ▸ hx)⟩,
       fun k hk => (aP.mp hk).elim
        (fun h => let ⟨a, b⟩ := h7 k h; ⟨a, b.imp_right fun ⟨c, d⟩ => ⟨c, lt_succ_of_lt d⟩⟩)
        fun h => by rw [bC.mp h]; exact ⟨hm, Or.inr ⟨rM, fK _⟩⟩,
       fun k1 h1 k2 h2 ne => by
        rcases by simpa using h1 with h1 | rfl <;> rcases by simpa using h2 with h2 | rfl
        · exact g2 _ h1 _ h2 ne
        · rw [rS]; exact h9 _ h1
        · exact h9 _ h2
        · exact (ne rfl).elim,
       fun k => (g3 k).trans ⟨fun ⟨a, b⟩ => ⟨jG _ a, b⟩, fun ⟨a, hl, hg⟩ =>
        ⟨(aP.mp a).resolve_right fun h => by
         cases bC.mp h; omega, hl, hg⟩⟩,
       fun i g0 hi h8 => (cP (cH.mp g0)).elim
        (fun hl => by
         rw [aP, bC, or_iff_left (LT.lt.ne hl), g4 i hl hi h8]
         exact ⟨fun h k hk ck => (aP.mp hk).elim (fun m => h k m ck) fun m => by
          have e := bC.mp m
          subst e; obtain ⟨_, _ | ⟨_, _⟩⟩ := ck <;> omega,
          fun h k hk => h k (jG _ hk)⟩)
        fun e => by
         subst e; simp only [aP, bC, or_true, true_iff]
         exact fun k hk ck => hk.elim (h9 k) fun e => by
          subst e; obtain ⟨_, _ | ⟨_, _⟩⟩ := ck <;> omega⟩
    · rw [if_neg hc]; refine ⟨g1, fun k h => let ⟨a, b⟩ := h7 k h
       ⟨a, b.imp_right fun ⟨c, d⟩ => ⟨c, lt_succ_of_lt d⟩⟩, g2, g3,
       fun i g0 hi h8 => (cP (cH.mp g0)).elim (g4 i · hi h8) fun e => by
        subst e; simp only [g5 (by omega), false_iff, not_forall]
        obtain ⟨k, hk, hnk⟩ : ∃ k ∈ pr, ¬ chainIndepAt al rk P i k = true := by
         by_contra ha; push Not at ha; exact hc (aY _ _ |>.mpr ⟨bF.mpr h8, lK.mpr ha⟩)
        exact ⟨k, hk, h7 k hk, hnk⟩⟩
 obtain ⟨h1, h2, h3, h4, h5⟩ := hf P.length le_rfl
 exact ⟨h1, fun k h => let ⟨a, b⟩ := h2 k h; ⟨a, by omega⟩, h3, fun k h => ((h4 k).mp h).1,
  fun i hi => h5 i hi hi, fun k hk hn => let ⟨a, b⟩ := h2 k hk
   ⟨a, (b.resolve_left fun hg => hn ((h4 k).mpr ⟨hk, a, hg⟩)).1⟩⟩
private theorem gS (top : ℕ) (al : CA → List ℕ) (rk : CA → ℕ)
    (P : Chain) (hY : ∀ A ∈ P, rk A ≤ top) (lo : ℕ) (lO : 1 ≤ lo) :
    let K := rD top lo al rk P
    K.Nodup ∧ (∀ k ∈ K, ∃ _ : k < P.length, lo ≤ rk P[k]) ∧
    (∀ k1 ∈ K, ∀ k2 ∈ K, k1 ≠ k2 → chainIndepAt al rk P k1 k2 = true) ∧
    (∀ i (hi : i < P.length), lo ≤ rk P[i] → (i ∈ K ↔ ∀ k ∈ K,
      (∃ _ : k < P.length,
        rk P[i] < rk P[k] ∨ rk P[k] = rk P[i] ∧ k < i) → chainIndepAt al rk P i k = true)) := by
 suffices go : ∀ d lo, 1 ≤ lo → top + 1 - lo = d →
  let K := ((range d).reverse.map (· + lo)).foldl (rF al rk P) []
  K.Nodup ∧ (∀ k ∈ K, ∃ _ : k < P.length, lo ≤ rk P[k]) ∧
  (∀ k1 ∈ K, ∀ k2 ∈ K, k1 ≠ k2 → chainIndepAt al rk P k1 k2 = true) ∧
  (∀ i (hi : i < P.length), lo ≤ rk P[i] → (i ∈ K ↔ ∀ k ∈ K,
   (∃ _ : k < P.length,
     rk P[i] < rk P[k] ∨ rk P[k] = rk P[i] ∧ k < i) → chainIndepAt al rk P i k = true)) from
  go _ lo lO rfl
 intro d; induction d with
 | zero => exact fun lo _ _ => ⟨nodup_nil, by
    simp, by simp, fun i hi _ => by have := hY P[i] (getElem_mem hi); omega⟩
 | succ d ih =>
   intro lo lO hd; obtain ⟨n0, b0, i0, c0⟩ := ih (lo + 1) (by omega) (by omega)
   have hl : (range (d + 1)).reverse.map (· + lo) = (range d).reverse.map (· + (lo + 1)) ++ [lo] :=
     by
    rw [range_succ_eq_map, reverse_cons, map_append, map_reverse, iN]
    simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1 lo]
   dsimp only; rw [hl, foldl_append, foldl_cons, foldl_nil]
   obtain ⟨nd, bd, id', sb, cl, nw⟩ := eA1 al rk P lo _ n0 b0 i0
   refine ⟨nd, fun k hk => let ⟨h, r⟩ := bd k hk; ⟨h, r⟩, id',
    fun i hi gE => (cP gE).elim (fun hg => ?_) fun e => (cl i hi e.symm).trans
     (forall_congr' fun k => imp_congr_right fun _ =>
       ⟨fun h ⟨a, b⟩ => h ⟨a, b.imp (by omega) fun ⟨r, l⟩ => ⟨e ▸ r, l⟩⟩,
        fun h ⟨a, b⟩ => h ⟨a, b.imp (by omega) fun ⟨r, l⟩ => ⟨e.symm ▸ r, l⟩⟩⟩)⟩
   rw [show (i ∈ greedyRankPass al rk P _ lo) ↔ _ from
    ⟨fun h => by_contra fun hn => by obtain ⟨_, r⟩ := nw i h hn; omega, sb i⟩, c0 i hi hg]
   exact ⟨fun h k hk ck => h k (by_contra fun hn => by
    obtain ⟨_, _⟩ := nw k hk hn; rcases ck with ⟨_, _ | _⟩ <;> omega) ck,
    fun h k hk => h k (sb k hk)⟩
private theorem yD {al : CA → List ℕ} {rk : CA → ℕ} {P : Chain} {top lo : ℕ}
    (ht : ∀ A ∈ P, rk A ≤ top) {K1 K2 : List ℕ}
    (b1 : ∀ k ∈ K1, ∃ _ : k < P.length, lo ≤ rk P[k]) (b2 : ∀ k ∈ K2, ∃ _ : k < P.length,
      lo ≤ rk P[k])
    (c1 : ∀ i (hi : i < P.length), lo ≤ rk P[i] → (i ∈ K1 ↔ ∀ k ∈ K1, (∃ _ : k < P.length,
      rk P[i] < rk P[k] ∨ rk P[k] = rk P[i] ∧ k < i) → chainIndepAt al rk P i k = true))
    (c2 : ∀ i (hi : i < P.length), lo ≤ rk P[i] → (i ∈ K2 ↔ ∀ k ∈ K2, (∃ _ : k < P.length,
      rk P[i] < rk P[k] ∨ rk P[k] = rk P[i] ∧ k < i) → chainIndepAt al rk P i k = true))
    (i : ℕ) : i ∈ K1 ↔ i ∈ K2 := by
 by_cases hi : ∃ h : i < P.length, lo ≤ rk P[i]
 · obtain ⟨hl, hg⟩ := hi
   suffices go : ∀ m i (hi : i < P.length),
     lo ≤ rk P[i] → (top - rk P[i]) * (P.length + 1) + i = m →
      (i ∈ K1 ↔ i ∈ K2) from go _ i hl hg rfl
   refine fun m => Nat.strong_induction_on m fun m ih i hi hg hm => ?_; rw [c1 i hi hg, c2 i hi hg]
   have pr k (ck : ∃ _ : k < P.length,
     rk P[i] < rk P[k] ∨ rk P[k] = rk P[i] ∧ k < i) : k ∈ K1 ↔ k ∈ K2 := by
    rcases ck with ⟨hk, l | ⟨e, l⟩⟩
    · have := ht P[k] (bP hk); have h :=
       iH (P.length + 1) (show top - rk P[k] + 1 ≤ top - rk P[i] by omega)
      rw [jX, Nat.one_mul] at h; exact ih _ (by omega) k hk (by omega) rfl
    · exact ih _ (by rw [← hm, e]; omega) k hk (by omega) rfl
   exact ⟨fun h k m ck => h k ((pr k ck).mpr m) ck, fun h k m ck => h k ((pr k ck).mp m) ck⟩
 · exact ⟨fun h => (hi ⟨(b1 i h).1, (b1 i h).2⟩).elim, fun h => (hi ⟨(b2 i h).1, (b2 i h).2⟩).elim⟩
private theorem xM (top R : ℕ) (hR : 1 ≤ R)
    (al : CA → List ℕ) (rk : CA → ℕ) (P : Chain)
    (hY : ∀ A ∈ P, rk A ≤ top) :
    ∀ i, i ∈ (rD top 1 al rk P).filter
        (fun k => match P[k]? with | some A => Nat.ble R (rk A) | none => false) ↔
      i ∈ rD top R al rk P := by
 obtain ⟨_, b1, _, c1⟩ := gS top al rk P hY 1 (le_refl 1)
 obtain ⟨_, hbR, _, hcR⟩ := gS top al rk P hY R hR
 refine yD hY (fun k hk => ?_) hbR (fun i hi gE => ?_) hcR
 · obtain ⟨k1, h1⟩ := aA.mp hk; obtain ⟨h0, _⟩ := b1 k k1; simp only [aK h0, aU] at h1
   exact ⟨h0, h1⟩
 · rw [aA, aK hi]; simp only [aU.mpr gE, and_true]; rw [c1 i hi (by omega)]; constructor
   · intro h k hk hck; exact h k (aA.mp hk).1 hck
   · intro h k hk ⟨h0, hor⟩; have hkR : R ≤ rk P[k] := by omega
     have h1 : k ∈ (rD top 1 al rk P).filter
      (fun m => match P[m]? with | some A => Nat.ble R (rk A) | none => false) :=
      aA.mpr ⟨hk, by
       rw [aK h0]; exact aU.mpr hkR⟩
     exact h k h1 ⟨h0, hor⟩

theorem chainGreedyExp_le_chainCliqueExp (n q : ℕ) (tr : TransList) (P : Chain) :
    evalExpPoly (chainGreedyExp n q tr P) ≤ evalExpPoly (chainCliqueExp n q tr P) := by
 let al := atomAlpha n tr; let rk := atomRank n q tr; let K := rD n 1 al rk P
 obtain ⟨nD, bD, hI, _⟩ := gS n al rk P (fun _ _ => eA7) 1 le_rfl
 let J := (range P.length).filter (natMem · K)
 have he i : i ∈ K ↔ i ∈ J := by
   simp only [J, aA, aM, eH]; exact ⟨fun h => ⟨(bD i h).1, h⟩, And.right⟩
 have hm : J ∈ (range P.length).sublists.filter (isIndepClique al rk P) := aA.mpr
  ⟨mem_sublists.mpr filter_sublist, lK.mpr fun i hi => by
   obtain ⟨hl, hp⟩ := bD i ((he i).mpr hi); simp only [aK hl, aY, aW, lK]
   exact ⟨hp, fun j hj => by
     if e : i = j then simp [e] else simp [hI _ ((he _).2 hi) _ ((he _).2 hj) e]⟩⟩
 simp only [chainGreedyExp, chainGreedyExpWith, chainCliqueExp]; rw [gK rk P nD (dQ.filter _) he]
 suffices hf : ∀ (Js : List (List ℕ)) (b : EP), expPolyNormal b → (∀ X ∈ Js,
   evalExpPoly (oU rk P X) ≤ evalExpPoly b ∨ X ∈ Js) →
  evalExpPoly b ≤ evalExpPoly (Js.foldl (fun a X =>
    if expPolyLt a (oU rk P X) then oU rk P X else a) b) ∧
  ∀ X ∈ Js, evalExpPoly (oU rk P X) ≤
   evalExpPoly (Js.foldl (fun a Y => if expPolyLt a (oU rk P Y) then oU rk P Y else a) b) from
  (hf _ [] trivial fun _ => Or.inr).2 J hm
 intro Js; induction Js with
 | nil => exact fun _ _ _ => ⟨le_rfl, by simp⟩
 | cons X Js ih =>
   intro b hb _; have hX := eZ rk P X
   obtain ⟨h1, h2⟩ := ih (if expPolyLt b (oU rk P X) then oU rk P X else b)
    (by split_ifs <;> assumption) fun _ => Or.inr
   exact ⟨((show evalExpPoly b ≤ evalExpPoly (if expPolyLt b (oU rk P X) = true then oU rk P X else
     b) from
    if h : expPolyLt b (indexSetExp rk P X) = true then by
      rw [if_pos h]; exact ((eW hb hX).mp h).le else by rw [if_neg h]).trans h1),
    fun Y hY => (aE.mp hY).elim (fun e =>
      e ▸ ((show evalExpPoly (indexSetExp rk P X) ≤ evalExpPoly (if expPolyLt b (indexSetExp rk P X)
       = true then indexSetExp rk P X else b) from if h : expPolyLt b (indexSetExp rk P X) = true
        then by rw [if_pos h] else by
     rw [if_neg h]; exact fG fun g => h ((eW hb hX).mpr g)).trans h1)) (h2 Y)⟩
private def zA (al : CA → List ℕ) (P : Chain) (k : ℕ) : ℕ := (List.range k).foldl (fun l m =>
    match P[k]?, P[m]? with
    | some Ak, some Am => if natSub (al Am) (al Ak) then l else m + 1
    | _, _ => l) 0
private def xD (al : CA → List ℕ) (P : Chain) (k : ℕ) : ℕ :=
  (List.range (P.length - 1 - k)).foldl (fun u d =>
    match P[k]?, P[k + 1 + d]? with
    | some Ak, some Am => if Nat.beq u (k + d) && natSub (al Am) (al Ak) then k + 1 + d else u
    | _, _ => u) k
private theorem vK (al : CA → List ℕ) (P : Chain) {k : ℕ} (hk : k < P.length) :
    zA al P k ≤ k ∧
    (∀ m (hm : m < P.length), zA al P k ≤ m → m ≤ k → ∀ a ∈ al P[m], a ∈ al P[k]) ∧
    (0 < zA al P k → ∃ pV : zA al P k - 1 < P.length,
      ¬ ∀ a ∈ al P[zA al P k - 1], a ∈ al P[k]) := by
 let st (l m : ℕ) : ℕ :=
  match P[k]?, P[m]? with
  | some Ak, some Am => if natSub (al Am) (al Ak) then l else m + 1
  | _, _ => l
 have hX : ∀ (t : ℕ), t ≤ k → (List.range t).foldl st 0 ≤ t ∧
  (∀ m (hm : m < P.length), (List.range t).foldl st 0 ≤ m → m < t → ∀ a ∈ al P[m], a ∈ al P[k]) ∧
  (0 < (List.range t).foldl st 0 → ∃ hp : (List.range t).foldl st 0 - 1 < P.length,
    ¬ ∀ a ∈ al P[(List.range t).foldl st 0 - 1], a ∈ al P[k]) := by
  intro t; induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht; obtain ⟨h1, h2, h3⟩ := ih (by omega); have h0 : t < P.length := by omega
    have sT : (List.range (t + 1)).foldl st 0 =
     if natSub (al P[t]) (al P[k]) then (List.range t).foldl st 0 else t + 1 := by
     rw [List.range_succ, fV, bU, iU]; simp [st, getElem?_eq_getElem hk, getElem?_eq_getElem h0]
    rw [sT]; by_cases hS : natSub (al P[t]) (al P[k]) = true
    · rw [if_pos hS]; refine ⟨by omega, fun m hm h4 h5 => ?_, h3⟩
      rcases cP (cH.mp h5) with lT | rfl
      · exact h2 m hm h4 lT
      · exact nM.mp hS
    · rw [if_neg hS]
      exact ⟨le_rfl, fun _ _ h4 h5 => by omega,
       fun _ => ⟨h0, by simpa [nM] using hS⟩⟩
 obtain ⟨h1, h2, h3⟩ := hX k le_rfl; refine ⟨h1, fun m hm h4 mK => ?_, h3⟩
 rcases cP mK with lT | rfl
 · exact h2 m hm h4 lT
 · exact fun _ h => h
private theorem tM (al : CA → List ℕ) (P : Chain) {k : ℕ} (hk : k < P.length) :
    k ≤ xD al P k ∧ xD al P k < P.length ∧
    (∀ m (hm : m < P.length), k ≤ m → m ≤ xD al P k → ∀ a ∈ al P[m], a ∈ al P[k]) ∧
    (xD al P k + 1 < P.length → ∃ nX : xD al P k + 1 < P.length,
      ¬ ∀ a ∈ al P[xD al P k + 1], a ∈ al P[k]) := by
 let st (u d : ℕ) : ℕ :=
  match P[k]?, P[k + 1 + d]? with
  | some Ak, some Am => if Nat.beq u (k + d) && natSub (al Am) (al Ak) then k + 1 + d else u
  | _, _ => u
 have hX : ∀ (t : ℕ), t ≤ P.length - 1 - k →
  k ≤ (List.range t).foldl st k ∧ (List.range t).foldl st k ≤ k + t ∧
  (∀ m (hm : m < P.length), k ≤ m → m ≤ (List.range t).foldl st k → ∀ a ∈ al P[m], a ∈ al P[k]) ∧
  ((List.range t).foldl st k < k + t → ∃ hn : (List.range t).foldl st k + 1 < P.length,
    ¬ ∀ a ∈ al P[(List.range t).foldl st k + 1], a ∈ al P[k]) := by
  intro t; induction t with
  | zero =>
    intro _; dsimp only [List.range_zero, foldl_nil]; refine ⟨le_rfl, le_rfl, ?_, fun h => by omega⟩
    intro m hm h1 h2; have mK : m = k := by omega
    have eQ : P[m] = P[k] := by congr 1
    rw [eQ]; exact fun _ h => h
  | succ t ih =>
    intro ht; obtain ⟨h1, h2, h3, h4⟩ := ih (by omega); have h0 : k + 1 + t < P.length := by omega
    let up := (List.range t).foldl st k
    have sT : (List.range (t + 1)).foldl st k =
     if Nat.beq up (k + t) && natSub (al P[k + 1 + t]) (al P[k]) then k + 1 + t else up := by
     rw [List.range_succ, fV, bU, iU]; simp [st, up, getElem?_eq_getElem hk, getElem?_eq_getElem h0]
    rw [sT]; change k ≤ up at h1; change up ≤ k + t at h2
    by_cases hD : (Nat.beq up (k + t) && natSub (al P[k + 1 + t]) (al P[k])) = true
    · rw [if_pos hD]; rw [aY, bF, nM] at hD
      refine ⟨by omega, by omega, fun m hm hkm hmu => ?_, fun h => by omega⟩
      rcases cP hmu with lT | rfl
      · exact h3 m hm hkm (by omega)
      · exact hD.2
    · rw [if_neg hD]; refine ⟨h1, by omega, h3, fun _ => ?_⟩
      rcases cP h2 with lT | eQ
      · exact h4 lT
      · exact ⟨by omega, fun aL => hD ((aY _ _).mpr
         ⟨bF.mpr eQ, nM.mpr (by
          simpa [eQ, Nat.add_assoc, Nat.add_comm 1 t] using aL)⟩)⟩
 obtain ⟨h1, h2, h3, h4⟩ := hX (P.length - 1 - k) le_rfl; have hklt : k < P.length := hk
 have hadd : k + (P.length - 1 - k) = P.length - 1 := by omega
 exact ⟨h1, by change xD al P k ≤ _ at h2; omega, h3,
  fun lT => h4 (by change xD al P k < _; omega)⟩
private theorem nV (al : CA → List ℕ) (P : Chain) {k m : ℕ}
    (hk : k < P.length) (hm : m < P.length) :
    (zA al P k ≤ m ∧ m ≤ xD al P k) ↔
      ∀ a ∈ intervalAlpha al P (min k m) (max k m), a ∈ al P[k] := by
 obtain ⟨l1, l2, hl3⟩ := vK al P hk; obtain ⟨r1, _, hr3, hr4⟩ := tM al P hk; constructor
 · rintro ⟨hlm, mR⟩ a ha; obtain ⟨x, hx, x1, x2, h0⟩ := eU.mp ha
   rcases le_or_gt x k with hxk | hkx
   · exact l2 x hx (by omega) hxk a h0
   · exact hr3 x hx (by omega) (by omega) a h0
 · intro aL; constructor
   · by_contra lT; push Not at lT; obtain ⟨hp, hnp⟩ := hl3 (by omega)
     exact hnp fun a ha => aL a (eU.mpr ⟨_, hp, by omega, by omega, ha⟩)
   · by_contra gT; push Not at gT; obtain ⟨hn, hnn⟩ := hr4 (by omega)
     exact hnn fun a ha => aL a (eU.mpr ⟨_, hn, by omega, by omega, ha⟩)
private theorem vB {S T : List ℕ} (hS : S.Nodup)
    (h0 : ∀ a ∈ S, a ∈ T) (hL : T.length ≤ S.length) :
    ∀ a, a ∈ S ↔ a ∈ T := fun a =>
  ⟨fun h => h0 a h, fun haT => by
    by_contra nA
    have nD : (a :: S).Nodup := dM.mpr ⟨nA, hS⟩
    have lE : (a :: S).length ≤ T.length := nD.length_le_of_subset fun b hb => by
      rcases aE.mp hb with rfl | hb
      · exact haT
      · exact h0 b hb
    simp only [bV] at lE; omega⟩
private theorem nS {al : CA → List ℕ} {rk : CA → ℕ}
    {P : Chain} {i k : ℕ} (hi : i < P.length) (hk : k < P.length) (nE : i ≠ k)
    (lE : rk P[i] ≤ rk P[k]) :
    chainIndepAt al rk P i k = false ↔ (zA al P k ≤ i ∧ i ≤ xD al P k) ∧
      (rk P[i] = rk P[k] → zA al P i ≤ k ∧ k ≤ xD al P i) := by
 rw [← Bool.not_eq_true]; have h1 := nV al P hk hi; have h2 := nV al P hi hk
 rw [Nat.min_comm i k, Nat.max_comm i k] at h2; rw [h1, h2]
 rcases lt_or_gt_of_ne nE with hik | hki
 · rw [rN hik hk]; have m1 : min k i = i := by omega
   have m2 : max k i = k := by omega
   rw [m1, m2]
   rcases cP lE with lT | eQ
   · simp [lT, show ¬ rk P[k] < rk P[i] by omega, LT.lt.ne lT]
   · simp only [eQ, lt_irrefl, IsEmpty.forall_iff, true_and, forall_const]
     rw [not_not]; exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
 · rw [rS, rN hki hi]; have m1 : min k i = k := by omega
   have m2 : max k i = i := by omega
   rw [m1, m2]
   rcases cP lE with lT | eQ
   · refine ⟨fun h => ⟨dX fun hn => h ⟨fun _ => hn,
      fun h2 => absurd h2 (by omega), fun h3 => absurd h3 (by omega)⟩,
      fun he => absurd he (by omega)⟩,
      fun ⟨h1, _⟩ h => h.1 lT h1⟩
   · simp only [eQ, lt_irrefl, IsEmpty.forall_iff, true_and, forall_const]; exact not_not
private theorem uP {B : Type} (f : B → EP) (hf : ∀ x, expPolyNormal (f x)) :
    ∀ (xs : List B) (b : B),
      let r := (xs.map f).foldl (fun a y => if expPolyLt y a then y else a) (f b)
      (∃ x ∈ b :: xs, r = f x) ∧ ∀ x ∈ b :: xs, evalExpPoly r ≤ evalExpPoly (f x)
  | [], b => ⟨⟨b, aC, rfl⟩, fun _ h => mem_singleton.mp h ▸ le_rfl⟩
  | c :: xs, b => by
    simp only [dZ, bU]; by_cases hl : expPolyLt (f c) (f b) = true
    · rw [if_pos hl]; obtain ⟨⟨x, hx, he⟩, hm⟩ := uP f hf xs c
      exact ⟨⟨x, aD b hx, he⟩, fun y hy => (aE.mp hy).elim
       (fun e => e ▸ (hm c aC).trans ((eW (hf c) (hf b)).mp hl).le) (hm y)⟩
    · rw [if_neg hl]; obtain ⟨⟨x, hx, he⟩, hm⟩ := uP f hf xs b
      refine ⟨⟨x, (aE.mp hx).elim (· ▸ aC) (aD b ∘ aD c), he⟩, fun y hy => ?_⟩
      rcases aE.mp hy with rfl | hy
      · exact hm y aC
      · rcases aE.mp hy with rfl | hy
        · exact (hm b aC).trans (fG (hl ∘ (eW (hf y) (hf b)).mpr))
        · exact hm y (aD b hy)
private theorem wE {B : Type} (f : B → EP) (hf : ∀ x, expPolyNormal (f x)) :
    ∀ (xs : List B) (a : EP), expPolyNormal a →
      let r := xs.foldl (fun b x => expPolyNAdd b (f x)) a
      expPolyNormal r ∧ evalExpPoly r = ordNAdd (evalExpPoly a) (gY (xs.map (evalExpPoly ∘ f)))
  | [], _, ha => ⟨ha, by simp [gY, kK]⟩
  | x :: xs, a, ha => by
    obtain ⟨h1, h2⟩ := wE f hf xs (expPolyNAdd a (f x)) (mG ha)
    exact ⟨h1, by simpa [gY, tQ ha (hf x), ordNAdd_assoc] using h2⟩
private theorem vM (al : CA → List ℕ) (rk : CA → ℕ) (P : Chain)
    {i j : ℕ} (hi : i < P.length) (hj : j < P.length) :
    chainIndepAt al rk P.reverse (P.length - 1 - i) (P.length - 1 - j) = chainIndepAt al rk P i j :=
      by
 have one : ∀ {a b}, a < b → b < P.length →
  chainIndepAt al rk P.reverse (P.length - 1 - b) (P.length - 1 - a) = chainIndepAt al rk P a b :=
    by
  intro a b hab hb
  have hU (S : List ℕ) : (∀ c ∈ intervalAlpha al P.reverse (P.length - 1 - b) (P.length - 1 - a),
    c ∈ S) ↔
   ∀ c ∈ intervalAlpha al P a b, c ∈ S := forall_congr' fun c => by
   simp only [eU, length_reverse]
   exact ⟨fun h ⟨m, hm, h1, h2, hc⟩ => h ⟨P.length - 1 - m, by omega, by omega, by omega,
    by simpa [show P.length - 1 - (P.length - 1 - m) = m by omega] using hc⟩,
    fun h ⟨m, hm, h1, h2, hc⟩ => h ⟨P.length - 1 - m, by
      omega, by omega, by omega, by simpa using hc⟩⟩
  refine Bool.eq_iff_iff.mpr ((chainIndepAt_lt_iff (by omega) (by simp; omega)).trans
   (Iff.trans ?_ (rN hab hb).symm))
  simp only [getElem_reverse, show P.length - 1 - (P.length - 1 - b) = b by omega,
   show P.length - 1 - (P.length - 1 - a) = a by omega, hU]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, fun e ⟨x, y⟩ => h3 e.symm ⟨y, x⟩⟩,
   fun ⟨h1, h2, h3⟩ => ⟨h2, h1, fun e ⟨x, y⟩ => h3 e.symm ⟨y, x⟩⟩⟩
 rcases fU i j with h | rfl | h
 · rw [rS]; exact one h hj
 · simp [wU]
 · rw [one h hi, rS]
private theorem vD (n : ℕ) (al : CA → List ℕ)
    (rk : CA → ℕ) (P : Chain) (nD : ∀ A ∈ P, (al A).Nodup) (hY : ∀ A ∈ P, rk A ≤ n)
    (hscc : ∃ i, ∃ hi : i < P.length, 0 < rk P[i])
    (hnosp : ∀ i (hi : i < P.length), 0 < rk P[i] → ¬ ∀ a ∈ chainAlpha al P, a ∈ al P[i]) :
    ∃ s, 1 ≤ s ∧ s < P.length ∧ ∀ k, k ∈ rD n 1 al rk P ↔
      k ∈ rD n 1 al rk (P.take s) ++ (rD n 1 al rk (P.drop s)).map (s + ·) := by
 let Cross (Q : Chain) (K : List ℕ) (s : ℕ) : Prop :=
  ∀ x (hx : x < Q.length) j (hj : j < Q.length), j ∈ K →
   ((x < s ∧ s ≤ j) ∨ (s ≤ x ∧ j < s)) → rk Q[x] ≤ rk Q[j] → chainIndepAt al rk Q x j = false →
   ∃ j0 ∈ K, (if x < s then j0 < s else s ≤ j0) ∧ ∃ h0 : j0 < Q.length,
    rk Q[x] < rk Q[j0] ∧ chainIndepAt al rk Q x j0 = false
 have g9 (Q : Chain) (K : List ℕ) (ks : ℕ) (hQn : ∀ A ∈ Q, (al A).Nodup)
  (bD : ∀ k ∈ K, k < Q.length) (hI : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → chainIndepAt al rk Q i j = true)
  (h7 : ks ∈ K) (g5 : ∀ hk : ks < Q.length, ∀ j ∈ K, ∀ hj : j < Q.length,
   (al Q[j]).length < (al Q[ks]).length ∨ (al Q[j]).length = (al Q[ks]).length ∧ rk Q[j] ≤ rk Q[ks])
  (hlp : 0 < zA al Q ks) : ∃ s, 1 ≤ s ∧ s < Q.length ∧ Cross Q K s := by
  have h4 := bD ks h7
  let ls := zA al Q ks; let us := xD al Q ks; let rs := rk Q[ks]
  obtain ⟨hls, h8, g3⟩ := vK al Q h4; obtain ⟨hus, _, h9, h6⟩ := tM al Q h4
  have g7 {i j} (hiK : i ∈ K) (h5 : j ∈ K) (hi : i < Q.length) (hj : j < Q.length) (ne : i ≠ j)
   (hr : rk Q[i] ≤ rk Q[j]) (h1 : zA al Q j ≤ i) (h2 : i ≤ xD al Q j)
   (he : rk Q[i] = rk Q[j] → zA al Q i ≤ j ∧ j ≤ xD al Q i) : False :=
   Bool.false_ne_true (((nS hi hj ne hr).mpr ⟨⟨h1, h2⟩, he⟩).symm.trans (hI i hiK j h5 ne))
  have gE {j} (h5 : j ∈ K) (hj : j < Q.length) (h1 : ls ≤ j) (h2 : j ≤ us) : rs ≤ rk Q[j] :=
   if e : j = ks then e ▸ le_rfl else fG fun l => g7 h5 h7 hj h4 e l.le h1 h2 (by omega)
  have nO {j} (h5 : j ∈ K) (hj : j < Q.length) (ne : j ≠ ks)
   (h1 : zA al Q j ≤ ks) (h2 : ks ≤ xD al Q j) : False := by
   have sU (a) (ha : a ∈ al Q[ks]) : a ∈ al Q[j] := ((nV al Q hj h4).mp ⟨h1, h2⟩) a
    (eU.mpr ⟨ks, h4, min_le_right .., dH .., ha⟩)
   have := (hQn Q[ks] (bP h4)).length_le_of_subset sU
   have ⟨hl, hr⟩ : (al Q[j]).length ≤ (al Q[ks]).length ∧ rk Q[j] ≤ rs :=
    (g5 h4 j h5 hj).elim (fun h => by omega) fun ⟨h, r⟩ => ⟨h.le, r⟩
   have eQ := vB (hQn Q[ks] (bP h4)) sU hl; have hj' := (nV al Q h4 hj).mpr fun a ha =>
    (eQ a).mpr (((nV al Q hj h4).mp ⟨h1, h2⟩) a (by rwa [min_comm, max_comm]))
   exact g7 h5 h7 hj h4 ne hr hj'.1 hj'.2 fun _ => ⟨h1, h2⟩
  let g6 (j : ℕ) (hj : j < Q.length) := rs < rk Q[j] ∨ rs = rk Q[j] ∧ ls ≤ j
  have hO : ∀ k3 s, ks - s = k3 → ls ≤ s → s ≤ ks →
   (∀ x, ls ≤ x → x < s → ∃ j0 ∈ K, j0 < s ∧ zA al Q j0 ≤ x ∧ x ≤ xD al Q j0 ∧
    ∀ h0 : j0 < Q.length, g6 j0 h0) →
   ∃ s', ls ≤ s' ∧ s' ≤ ks ∧
    (∀ x, ls ≤ x → x < s' → ∃ j0 ∈ K, j0 < s' ∧ zA al Q j0 ≤ x ∧ x ≤ xD al Q j0 ∧
     ∀ h0 : j0 < Q.length, g6 j0 h0) ∧
    (∀ j ∈ K, ∀ hj : j < Q.length, j < s' → s' ≤ xD al Q j → ¬ g6 j hj) ∧
    ∀ j ∈ K, ¬ (zA al Q j < s' ∧ s' ≤ j ∧ j < ks) := fun k3 => by
   induction k3 using Nat.strongRecOn with
   | ind k3 ih =>
     intro s hr h1 h2 hc
     by_cases hJ : ∃ j ∈ K, ∃ hj : j < Q.length, j < ks ∧ zA al Q j < s ∧ s ≤ xD al Q j ∧ g6 j hj
     · obtain ⟨j, h5, hj, q7, hljs, sU, hb⟩ := hJ
       have huk : xD al Q j < ks := fB (nO h5 hj q7.ne ((vK al Q hj).1.trans q7.le))
       have hju := (tM al Q hj).1
       exact ih (ks - (xD al Q j + 1)) (by omega) _ rfl (by omega) (by omega) fun x lx xs =>
        (lt_or_ge x s).elim (fun h => let ⟨j0, a, b, c, d, e⟩ := hc x lx h;
                                      ⟨j0, a, by omega, c, d, e⟩)
         fun _ => ⟨j, h5, by omega, by omega, by omega, fun _ => hb⟩
     · exact ⟨s, h1, h2, hc,
        fun j m hj js su b => hJ ⟨j, m, hj, by omega, (vK al Q hj).1.trans_lt js, su, b⟩,
        fun j m ⟨lj, sj, jk⟩ => have hj := bD j m; have := gE m hj (by omega) (by omega)
         hJ ⟨j, m, hj, jk, lj, sj.trans (tM al Q hj).1, by dsimp [g6]; omega⟩⟩
  obtain ⟨s, q8, k0, hE, k7, k8⟩ := hO (ks - ls) ls rfl le_rfl hls (by omega)
  refine ⟨s, by omega, by omega, fun x hx j hj h5 g1 k1 hni' => ?_⟩
  obtain ⟨⟨k9, q0⟩, heqxj⟩ := (nS hx hj (by omega) k1).mp hni'
  rcases g1 with ⟨k4, hsj⟩ | ⟨q9, hjs⟩
  · simp only [if_pos k4]; obtain rfl : j = ks := by
     rcases fU j ks with l | e | g
     · exact (k8 j h5 ⟨by omega, hsj, l⟩).elim
     · exact e
     · exact (nO h5 hj g.ne' (by omega) ((tM al Q hj).1.trans' g.le)).elim
    obtain ⟨j0, g8, k5, l0, u0, y0⟩ := hE x k9 k4; have g0 := bD j0 g8
    have q1 : rs ≤ rk Q[j0] := (y0 g0).elim Nat.le_of_lt (·.1.le)
    rcases cP (k1.trans q1) with l | he
    · exact ⟨j0, g8, k5, g0, l, (nS hx g0 (fun e => l.ne (e ▸ rfl)) l.le).mpr ⟨⟨l0, u0⟩, fun e =>
       absurd e l.ne⟩⟩
    · have hlj0 : ls ≤ j0 := ((y0 g0).resolve_left (by omega)).2; have g2 := heqxj (by omega)
      have y1 := (nV al Q g0 h4).mpr fun a ha => by
       obtain ⟨m, hm, _, _, k6⟩ := eU.mp ha
       exact ((nV al Q g0 hx).mp ⟨l0, u0⟩) a (eU.mpr
        ⟨x, hx, min_le_right .., dH .., ((nV al Q hx h4).mp g2) a
         (eU.mpr ⟨j, h4, min_le_right .., dH ..,
          h8 m hm (by omega) (by omega) a k6⟩)⟩)
      exact (nO g8 g0 (by omega) y1.1 y1.2).elim
  · simp only [if_neg (not_lt.mpr q9)]; have nA := k7 j h5 hj hjs (q9.trans q0)
    have : xD al Q j ≤ us := fG fun g => (lt_or_ge j ls).elim
     (fun l => nO h5 hj (by omega) ((vK al Q hj).1.trans (by omega)) (hus.trans g.le))
     fun l => (h6 (Nat.lt_of_le_of_lt g (tM al Q hj).2.1)).2 fun a ha =>
      h8 j hj l (by omega) a ((tM al Q hj).2.2.1 (us + 1)
       (Nat.lt_of_le_of_lt g (tM al Q hj).2.1) (by omega) g a ha)
    rcases lt_or_eq_of_le (show rk Q[x] ≤ rs by dsimp [g6] at nA; omega) with l | he
    · exact ⟨ks, h7, k0, h4, l,
       (nS hx h4 (by intro e; subst e; exact l.false) l.le).mpr ⟨⟨by omega, by omega⟩, fun e =>
         absurd e l.ne⟩⟩
    · obtain ⟨hp, hnp⟩ := g3 hlp; exact (hnp fun a ha => by
       have y2 := ((nV al Q hx hj).mp (heqxj (by dsimp [g6] at nA; omega))) a
        (eU.mpr ⟨ls - 1, hp, by omega, by omega, ha⟩)
       exact (le_or_gt x ks).elim (h8 x hx (by omega) · a y2)
        fun g => h9 x hx g.le (by omega) a y2).elim
 obtain ⟨_, bD, hI, y3⟩ := gS n al rk P hY 1 le_rfl
 let K := rD n 1 al rk P
 obtain ⟨i0, hi0, hp0⟩ := hscc
 have q2 : K ≠ [] := fun e => by have := (y3 i0 hi0 hp0).mpr (by simp [K, e]); simp [K, e] at this
 let sc (k : ℕ) := match P[k]? with | some A => (al A).length * (n + 1) + rk A | none => 0
 have mX : ∀ xs : List ℕ, xs ≠ [] → ∃ ks ∈ xs, ∀ j ∈ xs, sc j ≤ sc ks := fun xs => by
  induction xs with
  | nil => intro h; cases h rfl
  | cons x ys iy =>
    intro _; rcases ys with _ | ⟨y, zs⟩
    · exact ⟨x, aC, fun _ h => mem_singleton.mp h ▸ le_rfl⟩
    · obtain ⟨m, hm, g5⟩ := iy (jH y zs)
      exact if h : sc m ≤ sc x then ⟨x, aC, fun j hj =>
       (aE.mp hj).elim (· ▸ le_rfl) fun k => (g5 j k).trans h⟩
       else ⟨m, aD _ hm, fun j hj => (aE.mp hj).elim (fun e => by subst e; omega) (g5 j)⟩
 obtain ⟨ks, h7, q3⟩ := mX K q2; obtain ⟨h4, q4⟩ := bD ks h7
 have g5 (_ : ks < P.length) (j : ℕ) (h5 : j ∈ K) (hj : j < P.length) :
  (al P[j]).length < (al P[ks]).length ∨ (al P[j]).length = (al P[ks]).length ∧
    rk P[j] ≤ rk P[ks] := by
  have h := q3 j h5; simp only [sc, aK h4, aK hj] at h
  have := hY P[j] (bP hj); have := hY P[ks] (bP h4)
  rcases fU (al P[j]).length (al P[ks]).length with l | e | g
  · exact Or.inl l
  · refine Or.inr ⟨e, ?_⟩; rw [e] at h; have := Nat.le_of_add_le_add_left h; omega
  · exfalso
    have h1 : (al P[ks]).length * (n + 1) + (n + 1) ≤ (al P[j]).length * (n + 1) := by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right (n + 1) g
    have h2 : rk P[ks] < n + 1 := by omega
    exact bJ h (fH (Nat.add_lt_add_left h2 _) (Nat.le_add_right_of_le h1))
 obtain ⟨s, s1, s2, cR⟩ : ∃ s, 1 ≤ s ∧ s < P.length ∧ Cross P K s := by
  by_cases hlp : 0 < zA al P ks
  · exact g9 P K ks nD (fun k h => (bD k h).1) hI h7 g5 hlp
  · obtain ⟨_, _, h9, h6⟩ := tM al P h4
    have k2 : xD al P ks + 1 < P.length := fB fun g => hnosp ks h4 q4 fun a ha => by
     obtain ⟨m, hm, k6⟩ := qL.mp ha
     exact (le_or_gt m ks).elim ((vK al P h4).2.1 m hm (by omega) · a k6)
      (h9 m hm ·.le (by omega) a k6)
    let f (i : ℕ) := P.length - 1 - i
    have g4 {i} (h : i < P.length) : P.length - 1 - f i = i := by dsimp [f]; omega
    obtain ⟨s', s1, s2, hcr'⟩ := g9 P.reverse (K.map f) (f ks)
     (fun A h => nD A (mem_reverse.mp h))
     (fun _ h => by obtain ⟨i, hi, rfl⟩ := mem_map.mp h; have := (bD i hi).1; simp [f]; omega)
     (fun _ h1 _ h2 ne => by
      obtain ⟨i, hi, rfl⟩ := aF.mp h1; obtain ⟨j, hj, rfl⟩ := aF.mp h2
      exact (vM al rk P (bD i hi).1 (bD j hj).1).trans (hI i hi j hj (ne ∘ aH f)))
     (cU h7)
     (fun _ _ hj _ => by
      obtain ⟨j, h5, rfl⟩ := aF.mp hj; have y4 := (bD j h5).1
      simpa [g4 y4, g4 h4] using g5 h4 j h5 y4)
     (pos_of_ne_zero fun h0 => (h6 k2).2 fun a ha => by
      have h1 := (vK al P.reverse (k := f ks) (by simp [f]; omega)).2.1
       (f (xD al P ks + 1)) (by simp [f]; omega) (by omega) (by dsimp [f]; omega) a
       (by simpa [g4 k2] using ha)
      simpa [g4 h4] using h1)
    rw [length_reverse] at s2
    refine ⟨P.length - s', by omega, by omega, fun x hx j hj h5 hsd hr g7 => ?_⟩
    obtain ⟨_, zM, k5, _, hl, hf⟩ := hcr' (f x) (by simp [f]; omega) (f j) (by simp [f]; omega)
     (mem_map_of_mem h5) (by dsimp [f]; omega) (by simpa [g4 hx, g4 hj] using hr)
     ((vM al rk P hx hj).trans g7)
    obtain ⟨j0, g8, rfl⟩ := aF.mp zM; have g0 := (bD j0 g8).1
    exact ⟨j0, g8, by
      by_cases k4 : x < P.length - s' <;> by_cases y5 : f x < s' <;> simp only [k4, y5,
       ↓reduceIte] at k5 ⊢ <;> (dsimp [f] at y5 k5; omega), g0,
     by simpa [g4 hx, g4 g0] using hl, (vM al rk P hx g0).symm.trans hf⟩
 have g1 (o l : ℕ) (hol : o + l ≤ P.length) (ho : o = 0 ∧ l = s ∨ o = s ∧ l = P.length - s) :
  let S := (P.drop o).take l
  let KS := (K.filter fun k => Nat.ble o k && Nat.blt k (o + l)).map (· - o)
  ∀ d, d ∈ KS ↔ d ∈ rD n 1 al rk S := by
  intro S KS; have y6 : ∀ A ∈ S, rk A ≤ n := fun A h => hY A (fS (fC h))
  obtain ⟨_, bS, _, q5⟩ := gS n al rk S y6 1 le_rfl
  have hm (d : ℕ) : d ∈ KS ↔ d < l ∧ o + d ∈ K := by
   simp only [KS, aF, aA, aY, aU, aW]
   exact ⟨fun ⟨k, ⟨h1, h2, h3⟩, e⟩ => ⟨by omega, by rwa [← e, add_sub_of_le h2]⟩,
    fun ⟨h1, h2⟩ => ⟨o + d, ⟨h2, by omega, by omega⟩, by omega⟩⟩
  have q6 : S.length = l := by simp [S]; omega
  exact yD y6 (fun d hd => by
   obtain ⟨h1, h2⟩ := (hm d).mp hd
   exact ⟨q6 ▸ h1, by simpa [S, getElem_take, getElem_drop] using (bD _ h2).2⟩) bS
   (fun d hd gE => by
    rw [q6] at hd; have iP : o + d < P.length := by omega
    have sL (c) (hc : c < l) : chainIndepAt al rk S d c = chainIndepAt al rk P (o + d) (o + c) := by
     simpa [S, extract_eq_take_drop] using xL al rk P o l hol hd hc
    rw [hm d, and_iff_right hd, y3 (o + d) iP (by simpa [S] using gE)]
    exact ⟨fun h c hc ⟨q5, y7⟩ => (sL c (q6 ▸ q5)).trans (h (o + c) ((hm c).mp hc).2
     ⟨by omega, by simp only [S, getElem_take, getElem_drop] at y7; omega⟩),
     fun h k hkK ⟨hkP, y7⟩ => by
      by_cases g2 : o ≤ k ∧ k < o + l
      · simpa [sL (k - o) (by omega), add_sub_of_le g2.1] using
         h (k - o) ((hm _).mpr ⟨by omega, by rwa [add_sub_of_le g2.1]⟩)
          ⟨by omega, by simp only [S, getElem_take, getElem_drop, add_sub_of_le g2.1]; omega⟩
      · by_contra g7
        obtain ⟨j0, h1, h2, h3, hl, hf⟩ :=
          cR (o + d) iP k hkP hkK (by rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
         (by omega) (bG.mpr g7)
        have g0 : o ≤ j0 ∧ j0 < o + l :=
          by split_ifs at h2 <;> rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have ht := h (j0 - o) ((hm _).mpr ⟨by omega, by rwa [add_sub_of_le g0.1]⟩)
         ⟨by omega, Or.inl (by simpa [S, add_sub_of_le g0.1] using hl)⟩
        rw [sL _ (by omega), add_sub_of_le g0.1, hf] at ht; cases ht⟩) q5
 have hL := g1 0 s (by omega) (Or.inl ⟨rfl, rfl⟩)
 have hR := g1 s (P.length - s) (by omega) (Or.inr ⟨rfl, rfl⟩); dsimp only at hL hR
 simp only [drop_zero, Nat.sub_zero, map_id', Nat.zero_add,
  take_of_length_le (show (P.drop s).length ≤ P.length - s by simp)] at hL hR
 refine ⟨s, s1, s2, fun k => ?_⟩
 rw [aP, ← hL k]; simp only [aA, aY, aU, aW, bX, true_and, aF]
 rcases lt_or_ge k s with h | h
 · exact ⟨fun m => Or.inl ⟨m, h⟩, fun o => o.elim (·.1) fun ⟨_, _, e⟩ => by omega⟩
 · simp only [not_lt.mpr h, and_false, false_or]
   exact ⟨fun m => ⟨k - s, (hR _).mp (aF.mpr ⟨k, aA.mpr ⟨m, aY _ _ |>.mpr ⟨aU.mpr h,
     aW.mpr (by have := (bD k m).1; omega)⟩⟩, rfl⟩), by omega⟩,
    fun ⟨d, hd, e⟩ => by
     obtain ⟨k', hk', ek⟩ := aF.mp ((hR d).mpr hd); obtain ⟨m, hb⟩ := aA.mp hk'
     simp only [aY, aU] at hb; rwa [show k = k' by omega]⟩
private theorem yM (P : Chain) :
    ∀ (h0 : ℕ) (js : List ℕ), h0 ≤ P.length → js.Pairwise (· < ·) →
      (∀ j ∈ js, h0 ≤ j ∧ j < P.length) → let gs := rE P h0 js
      (∀ g ∈ gs, g.2 = (P.drop g.1).take g.2.length ∧ g.1 + g.2.length ≤ P.length) ∧
      (∀ g ∈ gs, 0 < h0 ∨ js ≠ [] → g.2.length < P.length) ∧
      (∀ m, h0 ≤ m → m < P.length → m ∉ js → ∃ g ∈ gs, g.1 ≤ m ∧ m < g.1 + g.2.length) ∧
      (∀ g1 ∈ gs, ∀ g2 ∈ gs, g1 ≠ g2 → g1.1 + g1.2.length < g2.1 ∨ g2.1 + g2.2.length < g1.1) ∧
      (∀ g1 ∈ gs, ∀ g2 ∈ gs, ∀ x1 x2, g1.1 ≤ x1 → x1 < g1.1 + g1.2.length →
        g2.1 ≤ x2 → x2 < g2.1 + g2.2.length → x1 < x2 → g1 ≠ g2 → ∃ j ∈ js, x1 < j ∧ j < x2) ∧
      gs.Nodup := by
 have gE : ∀ ks c, ks.Pairwise (· < ·) → (∀ x ∈ ks, c ≤ x) →
  ∀ g ∈ rE P c ks, c ≤ g.1 := fun ks => by
  induction ks with
  | nil => exact fun _ _ _ _ h => bC.mp h ▸ le_rfl
  | cons k ks ik => exact fun c hp hc g hg => (aE.mp hg).elim (· ▸ le_rfl) fun h =>
     have := hc k aC
     (by omega : c ≤ k + 1).trans (ik (k + 1) (cS.mp hp).2 (cS.mp hp).1 g h)
 intro h0 js; induction js generalizing h0 with
 | nil => exact fun hc _ _ =>
    ⟨fun _ h => List.mem_singleton.mp h ▸ ⟨by simp, by simp; omega⟩,
     fun _ h hp => List.mem_singleton.mp h ▸ by have := hp.resolve_right (· rfl); simp; omega,
     fun m h1 h2 _ => ⟨_, mem_singleton_self _, h1, by simp; omega⟩,
     fun _ h1 _ h2 n => (n ((bC.mp h1).trans (bC.mp h2).symm)).elim,
     fun _ h1 _ h2 _ _ _ _ _ _ _ n =>
      (n ((bC.mp h1).trans (bC.mp h2).symm)).elim,
     dV _⟩
 | cons j js ih =>
   intro hc pW h8; obtain ⟨hcj, jP⟩ := h8 j aC; obtain ⟨h9, g3⟩ := cS.mp pW
   obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (j + 1) jP g3
    fun k m => ⟨h9 k m, (h8 k (aD _ m)).2⟩
   let g0 : ℕ × Chain := (h0, (P.drop h0).take (j - h0))
   have h7 : g0.2.length = j - h0 := by simp [g0]; omega
   have gT := gE js (j + 1) g3 h9
   exact ⟨fun g h => (mem_cons.mp h).elim (· ▸ ⟨by simp [g0, h7], by simp [g0, h7]; omega⟩) (h1 g),
    fun g h _ => (aE.mp h).elim (fun e => by rw [e, h7]; omega)
     (h2 g · (Or.inl (bM j))),
    fun m cM hmP g4 => (lt_or_gt_of_ne (show m ≠ j from (g4 <| · ▸ aC))).elim
     (fun hl => ⟨g0, mem_cons_self, cM, by simp [g0, h7]; omega⟩) fun hg =>
      let ⟨g, m1, a, b⟩ := h3 m hg hmP (g4 ∘ aD _)
      ⟨g, aD _ m1, a, b⟩,
    fun g1 m1 g2 m2 n => by
     rcases aE.mp m1 with rfl | m1 <;> rcases aE.mp m2 with rfl | m2
     · exact (n rfl).elim
     · have := gT g2 m2; exact Or.inl (by simp [g0, h7]; omega)
     · have := gT g1 m1; exact Or.inr (by simp [g0, h7]; omega)
     · exact h4 _ m1 _ m2 n,
    fun g1 m1 g2 m2 x1 x2 a1 b1 a2 b2 hl n => by
     rcases aE.mp m1 with rfl | m1 <;> rcases aE.mp m2 with rfl | m2
     · exact (n rfl).elim
     · have := gT g2 m2; simp only [g0, h7] at b1; exact ⟨j, aC, by omega, by omega⟩
     · have := gT g1 m1; simp only [g0, h7] at b2; omega
     · exact let ⟨k, m, u, v⟩ := h5 _ m1 _ m2 x1 x2 a1 b1 a2 b2 hl n
        ⟨k, aD _ m, u, v⟩,
    nodup_cons.mpr ⟨fun m => by have := gT g0 m; simp [g0] at this; omega, h6⟩⟩

theorem chainForestExp_le_chainGreedyExp (n q : ℕ) (tr : TransList) (P : Chain) :
    evalExpPoly (chainForestExp n q tr P) ≤ evalExpPoly (chainGreedyExp n q tr P) := by
 let al := atomAlpha n tr; let rk := atomRank n q tr
 have hY {R : Chain} : ∀ A ∈ R, rk A ≤ n := fun _ _ => eA7
 have go : ∀ m (Q : Chain), Q.length = m → evalExpPoly (rC al rk m Q) ≤
  evalExpPoly (oU rk Q (rD n 1 al rk Q)) := fun m => by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro Q qM; rcases m with _ | m'; · simp [chainForestAux, evalExpPoly]
    simp only [chainForestAux]
    let sc := (range Q.length).filter fun i =>
      match Q[i]? with | some A => Nat.blt 0 (rk A) | none => false
    change evalExpPoly (if sc.isEmpty = true then _ else _) ≤ _
    by_cases hs : sc.isEmpty = true; · rw [if_pos hs]; simp [evalExpPoly]
    rw [if_neg hs]; obtain ⟨i0, h4⟩ := fX sc (isEmpty_eq_false_iff.mp (bG.mpr hs))
    have g9 := aM.mp (aA.mp h4).1
    have h7 : 0 < rk Q[i0] := by simpa [getElem?_eq_getElem g9, blt_eq] using (mem_filter.mp h4).2
    let sp := sc.filter fun i =>
      match Q[i]? with | some A => natSub (chainAlpha al Q) (al A) | none => false
    have mS (i) : i ∈ sp ↔ ∃ h : i < Q.length, 0 < rk Q[i] ∧ ∀ a ∈ chainAlpha al Q, a ∈ al Q[i] :=
      by
     simp only [sp, sc, aA, aM]
     exact ⟨fun ⟨⟨h, a⟩, b⟩ => ⟨h, by simpa [getElem?_eq_getElem h, blt_eq] using a,
      by simpa [getElem?_eq_getElem h, nM] using b⟩,
      fun ⟨h, a, b⟩ => ⟨⟨h, by simp [getElem?_eq_getElem h, blt_eq, a]⟩,
       by simp [getElem?_eq_getElem h, nM.mpr b]⟩⟩
    change evalExpPoly (if (!sp.isEmpty) = true then _ else _) ≤ _
    by_cases sP : (!sp.isEmpty) = true
    · rw [if_pos sP]; have nE : sp ≠ [] := fun e => by simp [e] at sP
      have pW : sp.Pairwise (· < ·) := (lY.filter _).filter _
      let rf (i : ℕ) := match Q[i]? with | some A => rk A | none => 0
      let R := sp.foldl (fun b i => max b (rf i)) 0
      have rQ : sp.foldl (fun b i =>
        match Q[i]? with | some A => max b (rk A) | none => b) 0 = R := by
       congr 1; ext b i; cases h : Q[i]? <;> simp [rf, h]
      change evalExpPoly (oW (sp.foldl (fun b i =>
        match Q[i]? with | some A => max b (rk A) | none => b) 0 - 1) 1
       (expPolyGe ((splitAtIndices Q sp).foldl (fun acc g => expPolyNAdd acc (rC al rk m' g.2)) [])
        (sp.foldl (fun b i => match Q[i]? with | some A => max b (rk A) | none => b) 0 - 1))) ≤ _
      rw [rQ]; have mX := mV rf sp 0; have h5 : 1 ≤ R := by
       obtain ⟨i, hi⟩ := fX _ nE; obtain ⟨h, p, _⟩ := (mS i).mp hi
       have : rf i ≤ R := mX.2.1 i hi; simp only [rf, aK h] at this; omega
      obtain ⟨i1, hi1, h8⟩ : ∃ i ∈ sp, rf i = R := by
       by_contra ha; have := mX.2.2 (R - 1) (bX _) fun i hi =>
        lt_iff_le_pred h5 |>.mp (jF (mX.2.1 i hi) fun e => ha ⟨i, hi, e⟩)
       change R ≤ R - 1 at this; omega
      obtain ⟨is, tl, tE⟩ := exists_cons_of_ne_nil (ne_nil_of_mem
       (show i1 ∈ sp.filter (fun x => Nat.beq (rf x) R) from aA.mpr ⟨hi1, bF.mpr h8⟩))
      have iM : is ∈ sp.filter (fun x => Nat.beq (rf x) R) := tE ▸ aC
      obtain ⟨h0, _, iS⟩ := (mS is).mp (aA.mp iM).1; have iR : rk Q[is] = R := by
       simpa [rf, getElem?_eq_getElem h0] using beq_eq.mp (mem_filter.mp iM).2
      have iL {j} (h9 : j ∈ sp) (hj : j < Q.length) (hr : rk Q[j] = R) : is ≤ j := by
       have hm : j ∈ is :: tl := tE ▸ mem_filter.mpr ⟨h9, by simp [rf, getElem?_eq_getElem hj, hr]⟩
       exact (aE.mp hm).elim (·.ge) ((cS.mp (tE ▸ pW.filter _)).1 j · |>.le)
      let gs := splitAtIndices Q sp
      obtain ⟨h3, gL, hE, dJ, sE, hgn⟩ := yM Q 0 sp (bX _) pW
       fun j h => ⟨bX _, ((mS j).mp h).1⟩
      have oT {j} (hj : j ∈ sp) {g} (hg : g ∈ gs) : ¬ (g.1 ≤ j ∧ j < g.1 + g.2.length) := by
       have : ∀ c js, js.Pairwise (· < ·) → j ∈ js → ∀ g ∈ rE Q c js,
        ¬ (g.1 ≤ j ∧ j < g.1 + g.2.length) := by
        intro c js; induction js generalizing c with
        | nil => intro _ h; cases h
        | cons a js ij =>
          intro hp hx g hg; obtain ⟨p1, p2⟩ := cS.mp hp
          rcases aE.mp hg with rfl | hg
          · rintro ⟨_, h2⟩; rw [jK] at h2; rcases aE.mp hx with rfl | hx
            · omega
            · have := p1 _ hx; omega
          · rcases aE.mp hx with rfl | hx
            · have lO : ∀ d ks, ks.Pairwise (· < ·) → (∀ x ∈ ks, d ≤ x + 1) →
               ∀ g ∈ rE Q d ks, d ≤ g.1 := by
               intro d ks; induction ks generalizing d with
               | nil => exact fun _ _ _ h => mem_singleton.mp h ▸ le_rfl
               | cons k ks ik =>
                 intro hp' hd g h
                 exact (aE.mp h).elim (· ▸ le_rfl) fun m => (hd k aC).trans
                  (ik (k + 1) (cS.mp hp').2 (fun _ h => le_succ_of_le ((cS.mp hp').1 _ h)) g m)
              have := lO (j + 1) js p2 (fun _ h => le_succ_of_le (p1 _ h)) g hg; omega
            · exact ij (a + 1) p2 hx g hg
       exact this 0 sp pW hj g hg
      have gG {g} (hg : g ∈ gs) {d} (hd : d < g.2.length) :
       g.2[d] = Q[g.1 + d]'(by have := (h3 g hg).2; omega) := by
       rcases g with ⟨o, r⟩; obtain ⟨e, _⟩ := h3 (o, r) hg; dsimp at hd e ⊢
       rw [show r[d] = ((Q.drop o).take r.length)[d]'(e ▸ hd) by congr 1]; simp
      have gsp (g : ℕ × Chain) := gS n al rk g.2 hY R h5
      let cD := is :: gs.flatMap fun g => (rD n R al rk g.2).map (g.1 + ·)
      have mC {k} : k ∈ cD ↔ k = is ∨ ∃ g ∈ gs, ∃ d ∈ rD n R al rk g.2, g.1 + d = k := by
       simp [cD, mem_flatMap, mem_map]
      have g0 : cD.Nodup := dM.mpr ⟨fun m => by
       obtain ⟨g, hg, hm1⟩ := aQ.mp m; obtain ⟨d, hd, e⟩ := aF.mp hm1
       have := ((gsp g).2.1 d hd).1; exact oT (aA.mp iM).1 hg ⟨by omega, by omega⟩,
       nodup_flatMap.mpr ⟨fun g _ => (gsp g).1.map fun _ _ => Nat.add_left_cancel,
        Pairwise.imp_of_mem (fun {g1 g2} h1 h2 ne _ x1 x2 => by
         obtain ⟨d1, m1, rfl⟩ := aF.mp x1; obtain ⟨d2, m2, e⟩ := aF.mp x2
         have := ((gsp g1).2.1 d1 m1).1; have := ((gsp g2).2.1 d2 m2).1
         have := dJ g1 h1 g2 h2 ne; omega) hgn⟩⟩
      have cR {x y} (hx : x < Q.length) (hy : y < Q.length) (ne : x ≠ y) (px : 0 < rk Q[x])
       (py : 0 < rk Q[y]) (hsp' : ∃ j ∈ sp, min x y ≤ j ∧ j ≤ max x y) (xn : x ∉ sp)
       (ys : y ∈ sp → rk Q[y] ≤ rk Q[x]) : chainIndepAt al rk Q x y = true := by
       obtain ⟨j, h9, j1, j2⟩ := hsp'; obtain ⟨hj, _, jsu⟩ := (mS j).mp h9
       have nb {z} (hz : z < Q.length) (pz : 0 < rk Q[z]) (zn : z ∉ sp)
        (h : ∀ a ∈ intervalAlpha al Q (min x y) (max x y), a ∈ al Q[z]) : False :=
        zn ((mS z).mpr ⟨hz, pz, fun a ha => h a (eU.mpr ⟨j, hj, j1, j2, jsu a ha⟩)⟩)
       have nx := nb hx px xn; by_cases ysp : y ∈ sp
       · have := ys ysp; rcases lt_or_gt_of_ne ne with h | h
         · rw [rN h hy]; simp only [min_eq_left h.le, max_eq_right h.le] at nx
           exact ⟨fun _ => nx, by omega, fun _ p => nx p.1⟩
         · rw [rS, rN h hx]; simp only [min_eq_right h.le, max_eq_left h.le] at nx
           exact ⟨by omega, fun _ => nx, fun _ p => nx p.2⟩
       · have ny := nb hy py ysp; rcases lt_or_gt_of_ne ne with h | h
         · rw [chainIndepAt_lt_iff h hy]; simp only [min_eq_left h.le,
            max_eq_right h.le] at nx; exact ⟨fun _ => nx, fun _ => by
              simpa [min_eq_left h.le, max_eq_right h.le] using ny, fun _ p => nx p.1⟩
         · rw [chainIndepAt_symm, chainIndepAt_lt_iff h hx]; simp only [min_eq_right h.le,
            max_eq_left h.le] at nx; exact ⟨fun _ => by
              simpa [min_eq_right h.le, max_eq_left h.le] using ny, fun _ => nx, fun _ p => nx p.2⟩
      obtain ⟨g3, g4, _, g5⟩ := gS n al rk Q hY 1 le_rfl
      have g6 : ∀ i, i ∈ rD n 1 al rk Q ↔ i ∈ cD :=
       yD hY g4 (fun k hk => (mC.mp hk).elim (· ▸ ⟨h0, by omega⟩)
        fun ⟨g, hg, d, hd, e⟩ => by
         obtain ⟨l, r⟩ := (gsp g).2.1 d hd; rw [gG hg l] at r; have := (h3 g hg).2
         exact ⟨by omega, by subst e; omega⟩) g5 fun i hi _ => by
        by_cases kL : rk Q[i] < R ∨ i ∈ sp ∧ i ≠ is ∧ rk Q[i] = R
        · refine iff_of_false (fun hc => (mC.mp hc).elim
           (fun e => by subst e; rcases kL with h | ⟨_, h, _⟩ <;> omega)
           fun ⟨g, hg, d, hd, e⟩ => by
            obtain ⟨l, r⟩ := (gsp g).2.1 d hd; have hri : R ≤ rk Q[i] :=
              by { subst e; rwa [← gG hg l] }; clear r; have r := hri
            exact kL.elim (fun _ => by omega) fun ⟨s, _⟩ => oT s hg ⟨by omega, by omega⟩)
           fun ha => bG.mp ((nS (al := al) (rk := rk) hi h0
            (by rintro rfl; rcases kL with h | ⟨_, h, _⟩ <;> omega)
            (by rw [iR]; rcases kL with h | ⟨_, _, h⟩ <;> omega)).mpr
            ⟨(nV al Q h0 hi).mpr fun a m => let ⟨x, hx, _, _, ax⟩ := eU.mp m
             iS a (qL.mpr ⟨x, hx, ax⟩),
             fun e => (nV al Q hi h0).mpr fun a m =>
              let ⟨x, hx, _, _, ax⟩ := eU.mp m
              ((mS i).mp (kL.resolve_left (by omega)).1).2.2 a (qL.mpr ⟨x, hx, ax⟩)⟩)
            (ha is aC ⟨h0, kL.imp (by omega)
             fun ⟨s, ne, r⟩ => ⟨by omega, jF (iL s hi r) ne.symm⟩⟩)
        · have gE : R ≤ rk Q[i] := by omega
          by_cases iQ : i ∈ sp
          · have heR : rk Q[i] = R := le_antisymm (by
             simpa [rf, getElem?_eq_getElem hi] using mX.2.1 i iQ) gE
            obtain rfl : i = is := dX fun ne => kL (Or.inr ⟨iQ, ne, heR⟩)
            exact iff_of_true aC fun k hk ⟨g7, h6⟩ => (mC.mp hk).elim
             (fun e => by subst e; rcases h6 with h | ⟨_, h⟩ <;> omega)
             fun ⟨g, hg, d, hd, e⟩ => by
              subst e; have := ((gsp g).2.1 d hd).1
              have ns : g.1 + d ∉ sp := fun s => oT s hg ⟨by omega, by omega⟩
              exact (rS ..).trans (cR g7 hi (fun e => ns (e ▸ iQ)) (by omega)
               (by omega) ⟨i, iQ, min_le_right .., dH ..⟩ ns fun _ => by omega)
          · obtain ⟨g, hg, g1, g2⟩ := hE i (bX _) hi iQ; have dL : i - g.1 < g.2.length := by omega
            have rK : rk g.2[i - g.1] = rk Q[i] := by rw [gG hg dL]; congr 2; omega
            have sI {d} (hd : d < g.2.length) : chainIndepAt al rk g.2 (i - g.1) d = chainIndepAt al
              rk Q i (g.1 + d) := by
             obtain ⟨e, l⟩ := h3 g hg
             simpa [← e, add_sub_of_le g1] using xL al rk Q g.1 g.2.length l dL hd
            rw [show i ∈ cD ↔ i - g.1 ∈ chainGreedyFrom n R al rk g.2 from
             ⟨fun h => by
              obtain ⟨g', hg', d, hd, e⟩ := (mC.mp h).resolve_left fun e => iQ (e ▸ (aA.mp iM).1)
              have := ((gsp g').2.1 d hd).1
              obtain rfl : g = g' := dX fun ne => by have := dJ g hg g' hg' ne; omega
              rwa [show i - g.1 = d by omega],
              fun h => mC.mpr (Or.inr ⟨g, hg, _, h, by omega⟩)⟩, (gsp g).2.2.2 _ dL (rK.symm ▸ gE)]
            exact ⟨fun h k hk ⟨g7, h6⟩ => (mC.mp hk).elim
             (fun e => e ▸ cR hi h0 (fun e => iQ (e ▸ (aA.mp iM).1)) (by omega) (by omega)
              ⟨is, (aA.mp iM).1, min_le_right .., dH ..⟩ iQ fun _ => by omega)
             fun ⟨g', hg', d, hd, e⟩ => by
              subst e; have dl := ((gsp g').2.1 d hd).1; by_cases gg : g = g'
              · subst gg; exact (sI dl).symm.trans (h d hd ⟨dl, by rw [rK, gG hg dl]; omega⟩)
              · have ne : i ≠ g'.1 + d := by have := dJ g hg g' hg' gg; omega
                exact cR hi g7 ne (by omega) (by omega) ((lt_or_gt_of_ne ne).elim
                 (fun l => let ⟨j, m, _, _⟩ := sE g hg g' hg' i _ g1 g2 (by omega) (by omega) l gg;
                           ⟨j, m, by omega, by omega⟩)
                 fun l =>
                   let ⟨j, m, _, _⟩ := sE g' hg' g hg _ i (by omega) (by omega) g1 g2 l (gg ·.symm);
                    ⟨j, m, by omega, by omega⟩)
                 iQ fun s => (oT s hg' ⟨by omega, by omega⟩).elim,
             fun h d hd ⟨dl, h6⟩ => (sI dl).trans (h _ (mC.mpr (Or.inr ⟨g, hg, d, hd, rfl⟩))
              ⟨by have := (h3 g hg).2; omega, by rw [rK, gG hg dl] at h6; omega⟩)⟩
      have hfn := (wE (fun g : ℕ × Chain => rC al rk m' g.2) (fun _ => eP ..) gs [] trivial).1
      rw [gK rk Q g3 g0 g6, gC, mF (R - 1) 1 (kY (R - 1) hfn), Nat.cast_one, mul_one,
       show evalExpPoly (oU rk Q [is]) = ω ^ ((R - 1 : ℕ) : Ordinal) by
        simp [indexSetExp, getElem?_eq_getElem h0, iR, show 0 < R by
          omega, expPolyInsert, evalExpPoly]]
      have g8 : ∀ (xs : List (ℕ × Chain)) (a : EP), expPolyNormal a → (∀ g ∈ xs, g ∈ gs) →
       evalExpPoly (expPolyGe (xs.foldl (fun b g => expPolyNAdd b (rC al rk m' g.2)) a) (R - 1)) ≤
       ordNAdd (evalExpPoly (expPolyGe a (R - 1))) (evalExpPoly (oU rk Q
        (xs.flatMap fun g => (rD n R al rk g.2).map (g.1 + ·)))) := fun xs => by
       induction xs with
       | nil => exact fun _ _ _ => by simp [indexSetExp, evalExpPoly, kK]
       | cons g xs ix =>
         intro a ha hs'; have hg := hs' g aC; have gl := gL g hg (Or.inr nE)
         have h1 := zZ (R - 1) (eP ..) (eZ ..)
          ((gJ al rk _ g.2 le_rfl m' _ (by omega) le_rfl).symm ▸ ih _ (qM ▸ gl) g.2 rfl)
         have h2 : evalExpPoly (expPolyGe (oU rk g.2 (rD n 1 al rk g.2)) (R - 1)) =
          evalExpPoly (oU rk Q ((rD n R al rk g.2).map (g.1 + ·))) := by
          rw [← mU rk g.2 h5]; obtain ⟨s1, s2⟩ := h3 g hg
          exact (gK rk g.2 ((gS n al rk g.2 hY 1 le_rfl).1.filter _) (gsp g).1
           (xM n R h5 al rk g.2 hY)).trans
           (by simpa [← s1] using kZ rk Q g.1 g.2.length s2 _ fun k m => ((gsp g).2.1 k m).1)
         refine (ix _ (mG ha) (hs' · ∘ aD _)).trans ?_
         rw [wW (R - 1) ha (eP ..), flatMap_cons, kH, oN]; exact gU _ (mA (h2 ▸ h1) _)
      exact gU _ (by simpa [expPolyGe, evalExpPoly, kG] using g8 gs [] trivial fun _ h => h)
    · rw [if_neg sP]; obtain ⟨s, hs1, hs2, sL⟩ := vD n al rk Q
       (fun A _ => wQ n tr A) hY ⟨i0, g9, h7⟩
       fun i hi hp ha => by have m := (mS i).mpr ⟨hi, hp, ha⟩; cases e : sp <;> simp [e] at m sP
      let fc (t : ℕ) := expPolyNAdd (rC al rk m' (Q.take t)) (rC al rk m' (Q.drop t))
      obtain ⟨t0, ts, k0⟩ := exists_cons_of_ne_nil (l := (range (Q.length - 1)).map (· + 1)) (by
        simp; omega)
      have sM : s ∈ t0 :: ts := k0 ▸ aF.mpr ⟨s - 1, aM.mpr (by omega), by omega⟩
      have mN := (uP fc (fun _ => mG (eP ..)) ts t0).2 s sM
      change evalExpPoly (match ((range (Q.length - 1)).map (· + 1)).map fc with
       | [] => [] | h :: tl => tl.foldl (fun b x => if expPolyLt x b then x else b) h) ≤ _
      rw [k0, dZ]; refine mN.trans ?_
      rw [tQ (eP ..) (eP ..),
       gJ al rk _ (Q.take s) le_rfl m' _ (by simp; omega) le_rfl,
       gJ al rk _ (Q.drop s) le_rfl m' _ (by simp; omega) le_rfl]
      obtain ⟨nK, _, _, _⟩ := gS n al rk Q hY 1 le_rfl
      obtain ⟨nL, bL, _, _⟩ := gS n al rk (Q.take s) hY 1 le_rfl
      obtain ⟨nR, bR, _, _⟩ := gS n al rk (Q.drop s) hY 1 le_rfl
      have eL : evalExpPoly (oU rk (Q.take s) (rD n 1 al rk (Q.take s))) =
       evalExpPoly (oU rk Q (rD n 1 al rk (Q.take s))) := by
       simpa using kZ rk Q 0 s (by omega) _ fun k m => by have := (bL k m).1; simp at this; omega
      have eR : evalExpPoly (oU rk (Q.drop s) (rD n 1 al rk (Q.drop s))) =
       evalExpPoly (oU rk Q ((rD n 1 al rk (Q.drop s)).map (s + ·))) := by
       simpa [extract_eq_take_drop, Nat.add_sub_cancel_left, take_of_length_le] using
        kZ rk Q s (Q.length - s) (by omega) _ fun k m => by simpa using (bR k m).1
      rw [gK rk Q nK
       (nL.append (nR.map fun _ _ => Nat.add_left_cancel) fun z hz hy => by
        obtain ⟨_, _, e⟩ := mem_map.mp hy; have := (bL z hz).1; simp at this; omega) sL,
       kH, ← eL, ← eR]
      exact (mA (ih _ (by simp; omega) _ rfl) _).trans (gU _ (ih _ (by simp; omega) _ rfl))
 exact go P.length P rfl
private def eA9 (A : Set (List ℕ)) (a : Ordinal) : Prop :=
 oZ A ∧ ∃ Ss : List (Set (List ℕ)), (∀ w ∈ A, ∃ S ∈ Ss, w ∈ S) ∧
 ∀ S ∈ Ss, S ⊆ A ∧ subwordOrdinal S ≤ ω ^ a
private theorem eA4 {n : ℕ} {A : Set (List ℕ)} (hn : ∀ w ∈ A, ∀ c ∈ w, c < n) {a : Ordinal}
    (Fs : List (Set (List (Fin n)))) (hc : ∀ u ∈ toFinLang n A, ∃ F ∈ Fs, u ∈ F)
    (hb : ∀ F ∈ Fs, subwordOrdinal F ≤ ω ^ a) : eA9 A a :=
  ⟨⟨n, hn⟩, Fs.map fun F => { w ∈ A | ∃ u ∈ F, u.map Fin.val = w },
    fun w hw => let ⟨u, hu⟩ := gX n w (hn w hw)
      let ⟨F, hF, m⟩ := hc u (show u.map Fin.val ∈ A from hu.symm ▸ hw)
      ⟨_, cU hF, hw, u, m, hu⟩,
    fun _ hS => by
      obtain ⟨F, hF, rfl⟩ := aF.mp hS; refine ⟨fun _ h => h.1, ?_⟩
      rw [oG fun w h => hn w h.1]
      exact (oE (L₂ := F) fun u hu => let ⟨v, hv, e⟩ := hu.2; dU.mpr iG e ▸ hv).trans (hb F hF)⟩
private theorem vX {A : Set (List ℕ)} {a : Ordinal} {K : ℕ}
    (hb : oZ A) (h : subwordOrdinal A ≤ ω ^ a * (K : Ordinal)) : eA9 A a := by
 obtain ⟨n, hn⟩ := hb; obtain ⟨Fs, hc, hf⟩ := kT a K _ (oG hn ▸ h); exact eA4 hn Fs hc hf
private theorem eA5 {A B : Set (List ℕ)} {a b : Ordinal}
    (hA : eA9 A a) (hB : eA9 B b) :
    ∃ K : ℕ, subwordOrdinal (oX A B) ≤ ω ^ ordNAdd a b * (K : Ordinal) := by
 obtain ⟨bA, SA, cA, dA⟩ := hA; obtain ⟨bB, SB, cB, dB⟩ := hB
 let pr := SA.flatMap fun S => SB.map (oX S)
 have h0 {X} (hX : X ∈ pr) : oZ X ∧ subwordOrdinal X ≤ ω ^ ordNAdd a b := by
  obtain ⟨S, hS, m⟩ := aQ.mp hX; obtain ⟨R, hR, rfl⟩ := aF.mp m
  exact ⟨qC (qD (dA S hS).1 bA) (qD (dB R hR).1 bB), mM (qD (dA S hS).1 bA) (qD (dB R hR).1 bB)
    (dA S hS).2 (dB R hR).2⟩
 refine ⟨pr.length, ((gA (L2 := ⋃ X ∈ pr, X) (fun _ (⟨u, hu, v, hv, e⟩ : _ ∈ oX A B) => by
  obtain ⟨S, hS, uS⟩ := cA u hu; obtain ⟨R, hR, vR⟩ := cB v hv
  exact e ▸ dY (aQ.mpr ⟨S, hS, cU hR⟩) ⟨u, uS, v, vR, rfl⟩)
  (sX pr id fun _ m => (h0 m).1)).trans
  (nU pr id fun _ m => (h0 m).1)).trans ?_⟩
 have hf : ∀ Xs : List (Set (List ℕ)), (∀ X ∈ Xs, subwordOrdinal X ≤ ω ^ ordNAdd a b) →
  gY (Xs.map subwordOrdinal) ≤ ω ^ ordNAdd a b * (Xs.length : Ordinal) := fun Xs => by
  induction Xs with
  | nil => simp [gY]
  | cons X tl it =>
    intro h; exact (mA (h X aC) _).trans
     ((gU _ (it (h · ∘ aD _))).trans_eq (eY _ tl.length))
 exact hf pr fun _ m => (h0 m).2

theorem subwordOrdinal_chainLang_le_forest (n q : ℕ) {tr : TransList}
    (htn : ∀ e ∈ tr, e.2.1 < n) {P : Chain} (hP : chainValid n q tr P) :
    subwordOrdinal (chainLang tr P) ≤ ω ^ evalExpPoly (chainForestExp n q tr P) := by
 let al := atomAlpha n tr; let rk := atomRank n q tr
 have go : ∀ m (Q : Chain), Q.length = m → chainValid n q tr Q →
  subwordOrdinal (chainLang tr Q) ≤ ω ^ evalExpPoly (rC al rk m Q) := fun m =>
  Nat.strongRecOn (motive := fun m => ∀ Q : Chain, Q.length = m → chainValid n q tr Q →
   subwordOrdinal (chainLang tr Q) ≤ ω ^ evalExpPoly (rC al rk m Q)) m fun m ih => by
   intro Q qM hQ; rcases m with _ | m'
   · simp [eq_nil_of_length_eq_zero qM, chainLang, langConcat, chainForestAux, evalExpPoly, gV]
   simp only [chainForestAux]
   let sc := (range Q.length).filter fun i =>
     match Q[i]? with | some A => Nat.blt 0 (rk A) | none => false
   change _ ≤ ω ^ evalExpPoly (if sc.isEmpty = true then _ else _); by_cases hs : sc.isEmpty = true
   · rw [if_pos hs]; simp only [evalExpPoly, opow_zero]
     have h1 : ∀ R : Chain, (∀ A ∈ R, ∃ c, A = inl c) → ∃ w, chainLang tr R = {w} := fun R => by
      induction R with
      | nil => exact fun _ => ⟨[], rfl⟩
      | cons A R iR =>
        intro h; obtain ⟨c, rfl⟩ := h A aC; obtain ⟨w, hw⟩ := iR (h · ∘ aD _)
        exact ⟨c :: w, by
          change langAppend {[c]} (chainLang tr R) = _; rw [hw]; ext; simp [langAppend]⟩
     obtain ⟨w, hw⟩ := h1 Q fun A hA => by
      obtain ⟨i, hi, rfl⟩ := getElem_of_mem hA
      cases e : Q[i] with
      | inl c => exact ⟨c, rfl⟩
      | inr t =>
        have hm : i ∈ sc := aA.mpr ⟨aM.mpr hi,
         by rw [aK hi, e]; have h1 := hQ _ (e ▸ bP hi); exact aW.mpr h1.2.2.1⟩
        cases es : sc <;> simp [es] at hm hs
     rw [hw, gV]
   rw [if_neg hs]
   let sp := sc.filter fun i =>
     match Q[i]? with | some A => natSub (chainAlpha al Q) (al A) | none => false
   have mS (i) : i ∈ sp ↔ ∃ h : i < Q.length, 0 < rk Q[i] ∧ ∀ a ∈ chainAlpha al Q, a ∈ al Q[i] := by
    simp only [sp, sc, aA, aM]
    exact ⟨fun ⟨⟨h, a⟩, b⟩ => ⟨h, by simpa [getElem?_eq_getElem h, blt_eq] using a,
     by simpa [getElem?_eq_getElem h, nM] using b⟩,
     fun ⟨h, a, b⟩ => ⟨⟨h, by simp [getElem?_eq_getElem h, blt_eq, a]⟩,
      by simp [getElem?_eq_getElem h, nM.mpr b]⟩⟩
   change _ ≤ ω ^ evalExpPoly (if (!sp.isEmpty) = true then _ else _)
   by_cases sP : (!sp.isEmpty) = true
   · rw [if_pos sP]; have nE : sp ≠ [] := fun e => by simp [e] at sP
     have pW : sp.Pairwise (· < ·) := (lY.filter _).filter _
     let R := sp.foldl (fun b i => match Q[i]? with | some A => max b (rk A) | none => b) 0
     have h5 {i} (his : i ∈ sp) (hi : i < Q.length) : rk Q[i] ≤ R := by
      have h1 := (mV (fun j => match Q[j]? with | some A => rk A | none => 0) sp 0).2.1 i his
      have h2 : sp.foldl (fun b j => max b (
        match Q[j]? with | some A => rk A | none => 0)) 0 = R := by
       congr 1; ext b j; cases Q[j]? <;> simp
      rwa [h2, aK hi] at h1
     let fA (g : ℕ × Chain) := rC al rk m' g.2
     let gs := (splitAtIndices Q sp).foldl (fun a g => expPolyNAdd a (fA g)) []
     obtain ⟨gN, gE⟩ := wE fA (fun _ => eP ..) (splitAtIndices Q sp) [] trivial
     simp only [evalExpPoly, kG] at gE
     change subwordOrdinal _ ≤ ω ^ evalExpPoly (oW (R - 1) 1 (expPolyGe ((splitAtIndices Q sp).foldl
       (fun b x => expPolyNAdd b (fA x)) []) (R - 1)))
     rw [mF (R - 1) 1 (kY (R - 1) gN), Nat.cast_one, mul_one, oP]
     refine gZ (gM htn hQ) fun x hx => ?_
     have hxU := uM htn Q hx
     have iT : ∀ h0 js, h0 ≤ Q.length → js.Pairwise (· < ·) → (∀ j ∈ js, j ∈ sp ∧ h0 ≤ j) →
      (0 < h0 ∨ js ≠ []) → ∃ sO < ω ^ ((R - 1 : ℕ) : Ordinal), eA9 (oY (chainLang tr (Q.drop h0)) x)
        (ordNAdd (gY ((rE Q h0 js).map (evalExpPoly ∘ fA))) sO) := by
      intro h0 js; induction js generalizing h0 with
      | nil =>
        intro _ _ _ hp
        have lT : (Q.drop h0).length < m' + 1 := by
          rw [← qM]; simp; have := hp.resolve_right (· rfl); omega
        have hv : chainValid n q tr (Q.drop h0) := fun A h => hQ A (fS h)
        refine ⟨0, opow_pos _ bH, vX (K := 1) (qD (fun _ h => h.1) (gM htn hv)) ?_⟩
        simp only [splitAtIndicesAux, map_singleton, iA, fA, gY, kK, Nat.cast_one, mul_one]
        rw [gJ al rk _ (Q.drop h0) le_rfl m' _ (cH.mp lT) le_rfl]
        exact (gA (fun _ h => h.1) (gM htn hv)).trans (ih _ lT _ rfl hv)
      | cons j js ij =>
        intro _ hp h7 _; obtain ⟨h4, hcj⟩ := h7 j aC; obtain ⟨hj, hjp, sU⟩ := (mS j).mp h4
        obtain ⟨p1, p2⟩ := cS.mp hp; obtain ⟨sR, hsR, cR⟩ := ij (j + 1) (by omega) p2
         (fun k m => ⟨(h7 k (aD _ m)).1, p1 k m⟩) (Or.inl (bM j))
        let g0 := (Q.drop h0).take (j - h0)
        have v0 : chainValid n q tr g0 := fun A h => hQ A (fS (fC h))
        have c0 : eA9 (chainLang tr g0) (evalExpPoly (fA (h0, g0))) :=
         vX (K := 1) (gM htn v0) (by
          simpa [fA, gJ al rk _ g0 le_rfl m' _ (by simp [g0]; omega) le_rfl] using
           ih _ (by simp [g0]; omega) g0 rfl v0)
        obtain ⟨xh, xX, aj, haj, cJ⟩ : ∃ xh, x <+ xh ∧ ∃ aj < ω ^ ((R - 1 : ℕ) : Ordinal),
         eA9 (oY (atomLang tr Q[j]) xh) aj := by
         have hri := h5 h4 hj
         cases e : Q[j] with
         | inl _ => simp [rk, atomRank, e] at hjp
         | inr t =>
           rcases t with ⟨K, p, p'⟩; obtain ⟨hK, hKq, hKr, h8, h9⟩ := hQ _ (e ▸ bP hj)
           obtain ⟨xh, xH, hsx⟩ : x ∈ downClosure (sccLang tr K p p') :=
            (tW htn hK h8 h9) ▸ fun c hc => by simpa [al, atomAlpha, e] using sU c (hxU c hc)
           obtain ⟨n1, h6⟩ := kR htn K p p'
           have lT : subwordOrdinal (toFinLang n1 (oY (sccLang tr K p p') xh)) <
            ω ^ ω ^ ((R - 1 : ℕ) : Ordinal) := by
            rw [← oG fun w h => h6 w h.1]
            exact (sSC n q hKr hK hKq htn rfl h8 h9 ▸ nJ ⟨n1, h6⟩ xH).trans_le
             ((jS aX).mpr ((jS aX).mpr
              (Nat.cast_le.mpr (by simp [rk, atomRank, e] at hri; omega))))
           obtain ⟨a, ha, Fs, hc, hb⟩ := qG (lV _ lC) lT
           exact ⟨xh, hsx, a, ha, by simpa [atomLang, e] using eA4 (fun w h => h6 w h.1) Fs hc hb⟩
        obtain ⟨K1, hK1⟩ := eA5 cJ cR; obtain ⟨K2, hK2⟩ := eA5 c0 (vX (qC cJ.1 cR.1) hK1)
        refine ⟨ordNAdd aj sR, eD haj hsR, vX (K := K2)
         (qD (fun _ h => h.1) (gM htn fun A h => hQ A (fS h))) ?_⟩
        refine ((gA (fun w hw0 => ?_) (qC c0.1 (qC cJ.1 cR.1))).trans hK2).trans ?_
        · have dC : Q.drop h0 = g0 ++ [Q[j]] ++ Q.drop (j + 1) := by
           conv_lhs => rw [← fJ (j - h0) (Q.drop h0)]
           rw [drop_drop, show h0 + (j - h0) = j by omega, dP hj, aJ]; rfl
          obtain ⟨hw, g1⟩ := hw0; rw [dC, kN, kN] at hw
          obtain ⟨_, ⟨u1, h1, u2, h2, rfl⟩, u3, h3, rfl⟩ := hw
          exact ⟨u1, h1, u2 ++ u3, ⟨u2, ⟨by simpa [chainLang, langConcat, langAppend] using h2,
           fun s => g1 ((xX.trans s).trans ((dF ..).trans (jT ..)))⟩,
           u3, ⟨h3, fun s => g1 (s.trans (dF ..))⟩, rfl⟩, (aJ ..).symm⟩
        · refine mul_le_mul_left ((jS aX).mpr ?_) _
          simp only [splitAtIndicesAux, dZ, gY, iA]; rw [← oN aj _ sR, oP aj, oN _ aj sR, ← oN]
     obtain ⟨sO, hsO, _, Ss, sC, sB⟩ := iT 0 sp (bX _) pW (fun _ h => ⟨h, bX _⟩) (Or.inr nE)
     rw [drop_zero] at sC sB; obtain ⟨lo, lO, sL⟩ := tJ (R - 1) gN
     have nA : ∀ p : EP, expPolyNormal p → (∀ t ∈ p, R - 1 ≤ t.1) →
      evalExpPoly p + lo = ordNAdd (evalExpPoly p) lo := fun p => by
      induction p with
      | nil => intro _ _; simp [evalExpPoly, kG]
      | cons a rs ir =>
        rcases a with ⟨d, c⟩; intro hp ha; obtain ⟨_, g2, hld⟩ := eE.mp hp; have g3 := gB g2 hld
        simp only [evalExpPoly, add_assoc, ir g2 (ha · ∘ aD _), ← eJ c (eD g3 (lO.trans_le
          ((jS aX).mpr (lA.mpr (ha _ aC))))),
         ← oN, eJ c g3]
     have lT : ordNAdd (gY ((splitAtIndices Q sp).map (evalExpPoly ∘ fA))) sO <
      ordNAdd (evalExpPoly (expPolyGe gs (R - 1))) (ω ^ ((R - 1 : ℕ) : Ordinal)) := by
      rw [← gE, sL, nA _ (kY _ gN) fun _ h => aU.mp (aA.mp h).2, oN]
      exact gH _ (eD lO hsO)
     have bN : oZ (oY (chainLang tr Q) x) := qD (fun _ h => h.1) (gM htn hQ)
     refine ((gA (L2 := ⋃ S ∈ Ss, S)
      (fun w h => let ⟨S, m, wS⟩ := sC w h; dY m wS)
      (sX Ss id fun S m => qD (sB S m).1 bN)).trans
      (nU Ss id fun S m => qD (sB S m).1 bN)).trans_lt ?_
     have hU : ∀ Xs : List (Set (List ℕ)), (∀ S ∈ Xs,
       S ∈ Ss) →
        gY (Xs.map subwordOrdinal) < ω ^ ordNAdd (evalExpPoly (expPolyGe gs (R - 1))) (ω ^ ((R - 1 :
         ℕ) : Ordinal)) := by
      intro Xs; induction Xs with
      | nil => exact fun _ => by simp [gY, Ordinal.opow_pos _ omega0_pos]
      | cons S Xs iX =>
        intro h; exact eD
         (((sB S (h S aC)).2).trans_lt ((cG aX).mpr lT))
         (iX fun T m => h T (aD _ m))
     exact hU Ss fun _ h => h
   · rw [if_neg sP]; have h2 : 2 ≤ Q.length := fG fun h => by
      obtain ⟨i, im⟩ := fX sc (isEmpty_eq_false_iff.mp (bG.mpr hs))
      have hi := aM.mp (aA.mp im).1; obtain rfl : i = 0 := by omega
      have hm : 0 ∈ sp := (mS 0).mpr ⟨hi, by
        simpa [getElem?_eq_getElem hi, blt_eq] using (mem_filter.mp im).2,
       fun a ha => by obtain ⟨k, hk, ak⟩ := qL.mp ha; simpa [show k = 0 by omega] using ak⟩
      cases e : sp <;> simp [e] at hm sP
     let fc (s : ℕ) := expPolyNAdd (rC al rk m' (Q.take s)) (rC al rk m' (Q.drop s))
     obtain ⟨t0, ts, g4⟩ := exists_cons_of_ne_nil (l := (range (Q.length - 1)).map (· + 1)) (by
       simp; omega)
     obtain ⟨s, sM, hme⟩ := (uP fc (fun _ => mG (eP ..)) ts t0).1
     obtain ⟨k, hk, rfl⟩ := aF.mp (g4 ▸ sM); have := aM.mp hk
     change subwordOrdinal _ ≤ ω ^ evalExpPoly (match ((range (Q.length - 1)).map (· + 1)).map fc
       with
      | [] => [] | h :: t => t.foldl (fun b x => if expPolyLt x b then x else b) h)
     rw [g4, map_cons]; dsimp only; rw [hme]; rw [tQ (eP ..) (eP ..),
      gJ al rk _ (Q.take (k + 1)) le_rfl m' _ (by simp; omega) le_rfl,
      gJ al rk _ (Q.drop (k + 1)) le_rfl m' _ (by simp; omega) le_rfl,
      ← fJ (k + 1) Q, kN]
     have vL : chainValid n q tr (Q.take (k + 1)) := fun A h => hQ A (fC h)
     have vR : chainValid n q tr (Q.drop (k + 1)) := fun A h => hQ A (fS h)
     exact mM (gM htn vL)
      (gM htn vR)
      (by have hl : (Q.take (k + 1)).length ≤ m' := by simp; omega
          simpa [gJ al rk _ (Q.take (k + 1)) le_rfl _ m' le_rfl hl] using ih _ (lt_succ_of_le hl) _
            rfl vL)
      (by have hl : (Q.drop (k + 1)).length ≤ m' := by simp; omega
          simpa [gJ al rk _ (Q.drop (k + 1)) le_rfl _ m' le_rfl hl] using ih _ (lt_succ_of_le hl) _
            rfl vR)
 exact go P.length P rfl hP
private theorem vT {c : ℕ} : ∀ {a b u v : List ℕ},
    c ∉ u → a ++ c :: b <+ u ++ c :: v → b <+ v
  | a, b, [], v, _, h =>
    cons_sublist_cons.mp ((dF a (c :: b)).trans h)
  | [], _, _ :: us, _, hu, h => by
    cases h with
    | cons _ h' => exact vT (a := []) (fun m => hu (aD _ m)) h'
    | cons_cons _ _ => exact (hu aC).elim
  | _ :: as, _, _ :: us, _, hu, h => by
    cases h with
    | cons _ h' => exact vT (fun m => hu (aD _ m)) h'
    | cons_cons _ h' => exact vT (fun m => hu (aD _ m)) h'
private theorem xT (c : ℕ) : ∀ {u : List ℕ}, c ∈ u → ∃ l r, u = l ++ c :: r ∧ c ∉ l
  | b :: bs, h => if h0 : b = c then ⟨[], bs, h0 ▸ rfl, bK⟩ else
    let ⟨l, r, he, hl⟩ := xT c ((aE.mp h).resolve_left (Ne.symm h0))
    ⟨b :: l, r, he ▸ rfl, fun m => (aE.mp m).elim (h0 ∘ Eq.symm) hl⟩
private theorem eB7 (sg : List (List ℕ × List ℕ)) (tl X Y : List ℕ)
    (hvp : ∀ t ∈ sg, ∀ a ∈ t.1, a ∈ t.2)
    (bL : ∀ L R v p, sg = L ++ (v, p) :: R → v ≠ [] → ∃ c, c ∉ p ∧ c ∈ R.flatMap Prod.snd ++ tl)
    (hS : (sg.flatMap Prod.snd ++ tl) ++ X <+ (sg.flatMap (fun t => t.1 ++ t.2) ++ tl) ++ Y) :
    X <+ (sg.flatMap Prod.snd ++ tl) ++ Y := by
 have go : ∀ m (ss : List (List ℕ × List ℕ)), ss.length = m → ∀ hd : List ℕ,
  (hd = [] ∨ ∃ c, c ∉ hd ∧ c ∈ ss.flatMap Prod.snd ++ tl) →
  (∀ t ∈ ss, ∀ a ∈ t.1, a ∈ t.2) →
  (∀ L R v p, ss = L ++ (v, p) :: R → v ≠ [] → ∃ c, c ∉ p ∧ c ∈ R.flatMap Prod.snd ++ tl) →
  (ss.flatMap Prod.snd ++ tl) ++ X <+ hd ++ ((ss.flatMap (fun t => t.1 ++ t.2) ++ tl) ++ Y) →
  X <+ (ss.flatMap Prod.snd ++ tl) ++ Y := fun m => by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro ss hm hd hD hv hb hs; subst hm
    rcases hD with rfl | ⟨c, g0, cM⟩
    · rcases ss with _ | ⟨⟨v, p⟩, rs⟩
      · exact ((append_sublist_append_left tl).mp (by simpa using hs)).trans
         (dF tl Y)
      · have hv' : ∀ t ∈ rs, ∀ a ∈ t.1, a ∈ t.2 := fun t h => hv t (aD _ h)
        have hb' : ∀ L R u q, rs = L ++ (u, q) :: R → u ≠ [] → _ :=
         fun L R u q e => hb ((v, p) :: L) R u q (e ▸ rfl)
        by_cases h8 : v = []
        · subst h8; have h1 := (append_sublist_append_left p).mp (by simpa [append_assoc] using hs)
          simpa [append_assoc] using (ih rs.length (lt_succ_self _) rs rfl [] (Or.inl rfl) hv' hb'
           (by simpa [append_assoc] using h1)).trans (sublist_append_right p _)
        · obtain ⟨c, g1, cR⟩ := hb [] rs v p rfl h8; have h7 := hv (v, p) aC
          simpa [append_assoc] using (ih rs.length (lt_succ_self _) rs rfl (v ++ p)
           (Or.inr ⟨c, fun m => g1 ((aP.mp m).elim (h7 c) id), cR⟩) hv' hb'
           ((sublist_append_right p _).trans (by simpa [append_assoc] using hs))).trans
           (dF p _)
    · have hfh : ∀ xs : List (List ℕ × List ℕ), (∀ t ∈ xs, c ∉ t.2) ∨
       ∃ h3 v p h0, xs = h3 ++ (v, p) :: h0 ∧ (∀ t ∈ h3, c ∉ t.2) ∧ c ∈ p := fun xs => by
       induction xs with
       | nil => exact Or.inl fun _ h => (bK h).elim
       | cons t rs ir =>
         by_cases hc : c ∈ t.2
         · exact Or.inr ⟨[], t.1, t.2, rs, rfl, fun _ h => (bK h).elim, hc⟩
         · exact ir.imp (fun h x m => (aE.mp m).elim (· ▸ hc) (h x))
            fun ⟨h3, v, p, h0, e, h1, h2⟩ => ⟨t :: h3, v, p, h0, e ▸ rfl,
             fun x m => (aE.mp m).elim (· ▸ hc) (h1 x), h2⟩
      have nF : ∀ {xs : List (List ℕ × List ℕ)}, (∀ t ∈ xs, ∀ a ∈ t.1, a ∈ t.2) →
       (∀ t ∈ xs, c ∉ t.2) → c ∉ xs.flatMap (fun t => t.1 ++ t.2) := fun h1 h2 m => by
       obtain ⟨t, ht, hm⟩ := aQ.mp m; exact h2 t ht ((aP.mp hm).elim (h1 t ht c) id)
      rcases hfh ss with aL | ⟨h3, v, p, h0, rfl, h9, g1⟩
      · have hct : c ∈ tl := (aP.mp cM).resolve_left fun m =>
         let ⟨t, ht, hc⟩ := aQ.mp m; aL t ht hc
        obtain ⟨tL, tR, rfl, htL⟩ := xT c hct; have h1 : tR ++ X <+ tR ++ Y := vT
         (a := ss.flatMap Prod.snd ++ tL)
         (u := hd ++ ss.flatMap (fun t => t.1 ++ t.2) ++ tL)
         (fun m => by simp only [aP] at m; exact m.elim (·.elim g0 (nF hv aL)) htL)
         (by simpa [append_assoc] using hs)
        exact ((lU tR).mp h1).trans
         (by simpa [append_assoc] using sublist_append_right (ss.flatMap Prod.snd ++ (tL ++ [c] ++
              tR)) Y)
      · obtain ⟨pL, pR, g5, hpL⟩ := xT c g1
        have sL : h0.length < (h3 ++ (v, p) :: h0).length := by simp; omega
        have h4 : ∀ t ∈ h3, ∀ a ∈ t.1, a ∈ t.2 := fun t h => hv t (jG _ h)
        have h5 : ∀ t ∈ h0, ∀ a ∈ t.1, a ∈ t.2 := fun t h => hv t (iV _ (aD _ h))
        have h6 : ∀ L R u q, h0 = L ++ (u, q) :: R → u ≠ [] → _ :=
         fun L R u q e => hb (h3 ++ (v, p) :: L) R u q (by simp [e, append_assoc])
        have h7 : ∀ a ∈ v, a ∈ p := hv (v, p) (iV _ aC)
        have g2 : X <+ (h0.flatMap Prod.snd ++ tl) ++ Y := by
         by_cases cV : c ∈ v
         · obtain ⟨vL, vR, h8, hvL⟩ := xT c cV
           obtain ⟨c', g3, g4⟩ := hb h3 h0 v p rfl (by rintro rfl; cases cV)
           have d1 := vT (a := h3.flatMap Prod.snd ++ pL)
            (b := pR ++ ((h0.flatMap Prod.snd ++ tl) ++ X))
            (u := hd ++ h3.flatMap (fun t => t.1 ++ t.2) ++ vL)
            (v := (vR ++ p) ++ ((h0.flatMap (fun t => t.1 ++ t.2) ++ tl) ++ Y))
            (fun m => by simp only [aP] at m; exact m.elim (·.elim g0 (nF h4 h9)) hvL)
            (by conv_lhs at hs => rw [flatMap_append, flatMap_cons, g5]
                conv_rhs at hs => rw [flatMap_append, flatMap_cons, h8]
                simpa [append_assoc] using hs)
           exact ih h0.length sL h0 rfl (vR ++ p)
            (Or.inr ⟨c', fun m => g3 ((aP.mp m).elim (fun x => h7 c' (h8 ▸ iV _ (aD _ x))) id), g4⟩)
            h5 h6 ((dF pR _).trans d1)
         · have d1 := vT (a := h3.flatMap Prod.snd ++ pL)
            (b := pR ++ ((h0.flatMap Prod.snd ++ tl) ++ X))
            (u := hd ++ h3.flatMap (fun t => t.1 ++ t.2) ++ v ++ pL)
            (v := pR ++ ((h0.flatMap (fun t => t.1 ++ t.2) ++ tl) ++ Y))
            (fun m => by simp only [aP] at m; exact m.elim (·.elim (·.elim g0 (nF h4 h9)) cV) hpL)
            (by simpa [g5, append_assoc] using hs)
           exact ih h0.length sL h0 rfl [] (Or.inl rfl) h5 h6
            (by simpa [append_assoc] using (append_sublist_append_left pR).mp d1)
        simpa [append_assoc] using g2.trans (sublist_append_right (h3.flatMap Prod.snd ++ p) _)
 exact go sg.length sg rfl [] (Or.inl rfl) hvp bL hS
private theorem eE5 (sg : List (List ℕ × List ℕ)) (hd X Y : List ℕ)
    (hvp : ∀ t ∈ sg, ∀ a ∈ t.1, a ∈ t.2)
    (bL : ∀ L R v p, sg = L ++ (v, p) :: R → v ≠ [] → ∃ c, c ∉ p ∧ c ∈ hd ++ L.flatMap Prod.snd)
    (hS : X ++ (hd ++ sg.flatMap Prod.snd) <+ Y ++ (hd ++ sg.flatMap (fun t => t.2 ++ t.1))) :
    X <+ Y ++ (hd ++ sg.flatMap Prod.snd) := by
 let rev (t : List ℕ × List ℕ) := (t.1.reverse, t.2.reverse)
 have f1 : ∀ s : List (List ℕ × List ℕ), (s.reverse.map rev).flatMap Prod.snd =
  (s.flatMap Prod.snd).reverse := fun s => by
  induction s with | nil => rfl | cons t s ih => simp [rev, ← ih]
 have f2 : ∀ s : List (List ℕ × List ℕ), (s.reverse.map rev).flatMap (fun t => t.1 ++ t.2) =
  (s.flatMap (fun t => t.2 ++ t.1)).reverse := fun s => by
  induction s with | nil => rfl | cons t s ih => simp [rev, ← ih, append_assoc]
 have h := eB7 (sg.reverse.map rev) hd.reverse X.reverse Y.reverse
  (fun _ ht => by
   obtain ⟨u, hu, rfl⟩ := aF.mp ht
   exact fun a ha => mem_reverse.mpr (hvp u (mem_reverse.mp hu) a (mem_reverse.mp ha)))
  (fun L R v p he nE => by
   have he' : sg = (R.reverse.map rev) ++ (v.reverse, p.reverse) :: (L.reverse.map rev) := by
    have h1 := aH (fun l => l.reverse.map rev) he
    simpa [rev, map_reverse, List.map_map, Function.comp_def, append_assoc] using h1
   obtain ⟨c, hcp, cM⟩ := bL _ _ v.reverse p.reverse he' (by simpa using nE)
   refine ⟨c, mt mem_reverse.mpr hcp, aP.mpr ((aP.mp cM).symm.imp ?_ mem_reverse.mpr)⟩
   intro hm; obtain ⟨t, ht, hc⟩ := aQ.mp hm; obtain ⟨u, hu, rfl⟩ := aF.mp ht; rw [mem_reverse] at hu
   exact aQ.mpr ⟨u, hu, mem_reverse.mp hc⟩)
  (by rw [f1, f2]; simpa [reverse_append, append_assoc] using reverse_sublist.mpr hS)
 rw [f1] at h; simpa [reverse_append, append_assoc] using reverse_sublist.mpr h

theorem clique_le_subwordOrdinal_chainLang (n q : ℕ) {tr : TransList}
    (htn : ∀ e ∈ tr, e.2.1 < n) {P : Chain} (hP : chainValid n q tr P) :
    ω ^ evalExpPoly (chainCliqueExp n q tr P) ≤ subwordOrdinal (chainLang tr P) := by
 let al := atomAlpha n tr; let rk := atomRank n q tr
 have g0 (i : ℕ) (hi : i < P.length) : ∃ w0 k5 k6 : List ℕ,
  w0 ∈ atomLang tr P[i] ∧ (∀ a ∈ al P[i], a ∈ w0) ∧
  (0 < rk P[i] → (∀ v ∈ atomLang tr P[i], k5 ++ v ++ k6 ∈ atomLang tr P[i]) ∧
   (∀ a, a ∈ al P[i] ↔ a ∈ k5) ∧ (∀ a, a ∈ al P[i] ↔ a ∈ k6)) := by
  cases e : P[i] with
  | inl c => exact ⟨[c], [], [], rfl, fun _ h => h, fun h => by simp [rk, atomRank] at h⟩
  | inr t =>
    obtain ⟨hK, _, _, hp, hp'⟩ := hP _ (e ▸ bP hi); obtain ⟨w0, hw0, hwc⟩ := nW htn hK hp hp'
    obtain ⟨k5, pR, hpc⟩ := nW htn hK hp hp; obtain ⟨k6, q9, sC⟩ := nW htn hK hp' hp'
    exact ⟨w0, k5, k6, hw0, hwc, fun _ => ⟨fun _ hv => (pR.append hv).append q9,
     fun a => ⟨hpc a, pR.labels_mem_sccAlpha htn a⟩,
     fun a => ⟨sC a, q9.labels_mem_sccAlpha htn a⟩⟩⟩
 let w0F (i : ℕ) := if h : i < P.length then (g0 i h).choose else []
 let pF (i : ℕ) := if h : i < P.length then (g0 i h).choose_spec.choose else []
 let sF (i : ℕ) := if h : i < P.length then (g0 i h).choose_spec.choose_spec.choose else []
 have pN (i : ℕ) (hi : i < P.length) :
  w0F i ∈ atomLang tr P[i] ∧ (∀ a ∈ al P[i], a ∈ w0F i) ∧
  (0 < rk P[i] → (∀ v ∈ atomLang tr P[i], pF i ++ v ++ sF i ∈ atomLang tr P[i]) ∧
   (∀ a, a ∈ al P[i] ↔ a ∈ pF i) ∧ (∀ a, a ∈ al P[i] ↔ a ∈ sF i)) := by
  simpa only [w0F, pF, sF, dif_pos hi] using (g0 i hi).choose_spec.choose_spec.choose_spec
 have q0 : ∀ (m : ℕ) (J : List ℕ), J.length = m → J.Nodup →
  (∀ i ∈ J, ∃ hi : i < P.length, 0 < rk P[i]) →
  (∀ i ∈ J, ∀ j ∈ J, i ≠ j → chainIndepAt al rk P i j = true) →
  ∀ frz : ℕ → List ℕ, (∀ i (hi : i < P.length), i ∉ J → ∀ a, a ∈ al P[i] ↔ a ∈ frz i) →
  ∃ F : (ω ^ evalExpPoly (oU rk P J)).ToType → ℕ → List ℕ,
   (∀ x i (hi : i < P.length), (i ∉ J → F x i = frz i) ∧
    (i ∈ J → ∃ v ∈ atomLang tr P[i], F x i = pF i ++ v ++ sF i)) ∧
   ∀ x y, x < y → ¬ (range P.length).flatMap (F y) <+ (range P.length).flatMap (F x) := by
  intro m; induction m with
  | zero =>
    intro J g9 _ _ _ frz _; rw [dD g9]
    refine ⟨fun _ => frz, fun _ _ _ => ⟨fun _ => rfl, fun h => by cases h⟩, fun x y q1 => ?_⟩
    have h1 : typein ((· < ·) : (ω ^ evalExpPoly (oU rk P [])).ToType → _ → Prop) y < 1 := by
     simpa [show evalExpPoly (indexSetExp rk P []) = 0 from rfl] using typein_lt_self y
    exact (not_lt.mpr bot_le ((Order.lt_one_iff.mp h1) ▸ (typein_lt_typein _).mpr q1 : _ < (0 :
      Ordinal))).elim
  | succ m ihm =>
    intro J g9 g1 jB h7 frz g6
    let sc (k : ℕ) : ℕ :=
      match P[k]? with | some A => rk A * (n + 1) + (n - (al A).length) | none => 0
    have mN : ∀ xs : List ℕ, xs ≠ [] → ∃ j ∈ xs, ∀ k ∈ xs, sc j ≤ sc k := fun xs => by
     induction xs with
     | nil => intro h; cases h rfl
     | cons x ys iy =>
       intro _; rcases ys with _ | ⟨y, zs⟩
       · exact ⟨x, aC, fun _ h => mem_singleton.mp h ▸ le_rfl⟩
       · obtain ⟨b, hb, y0⟩ := iy (jH y zs)
         exact if h : sc x ≤ sc b then ⟨x, aC, fun k hk =>
          (aE.mp hk).elim (· ▸ le_rfl) fun m => h.trans (y0 k m)⟩
          else ⟨b, aD _ hb, fun k hk =>
           (aE.mp hk).elim (fun e => by subst e; omega) (y0 k)⟩
    obtain ⟨j, g8, q2⟩ := mN J (jQ (by omega)); obtain ⟨hj, h4⟩ := jB j g8
    have h8 (k : ℕ) (hk : k < P.length) : (al P[k]).length ≤ n :=
     ((wQ n tr P[k]).length_le_of_subset fun a ha => aM.mpr
      (by cases e : P[k] with
          | inl c =>
             exact mem_singleton.mp (by simpa [al, atomAlpha,
              e] using ha) ▸ hP _ (e ▸ getElem_mem hk)
          | inr t => exact (gP.mp (by simpa [al, atomAlpha, e] using ha)).1)).trans_eq length_range
    have h9 (k : ℕ) (g3 : k ∈ J) (hk : k < P.length) :
     rk P[j] < rk P[k] ∨ rk P[j] = rk P[k] ∧ (al P[k]).length ≤ (al P[j]).length := by
     have h := q2 k g3; simp only [sc, aK hj, aK hk] at h; have := h8 j hj; have := h8 k hk
     rcases fU (rk P[j]) (rk P[k]) with l | e | g
     · exact Or.inl l
     · exact Or.inr ⟨e, by rw [e] at h; omega⟩
     · exfalso; have : (rk P[k] + 1) * (n + 1) ≤ rk P[j] * (n + 1) := iH _ g
       rw [jX, Nat.one_mul] at this; omega
    let rj := rk P[j]; let J' := J.erase j
    have h3 (k : ℕ) : k ∈ J' ↔ k ∈ J ∧ k ≠ j := g1.mem_erase_iff.trans and_comm
    have q3 : J'.length = m := by rw [length_erase_of_mem g8, g9]; rfl
    have k0 (k : ℕ) (hk' : k ∈ J') (hk : k < P.length) :
     ∃ c ∈ intervalAlpha al P (min k j) (max k j), c ∉ al P[k] := by
     by_contra nO; have aL : ∀ a ∈ intervalAlpha al P (min k j) (max k j), a ∈ al P[k] :=
      fun a ha => dX fun hn => nO ⟨a, ha, hn⟩
     obtain ⟨g3, nE⟩ := (h3 k).mp hk'; have eQ (hl : (al P[k]).length ≤ (al P[j]).length) :
      ∀ a ∈ intervalAlpha al P (min k j) (max k j), a ∈ al P[j] := fun a ha =>
      (vB (wQ n tr P[j]) (fun b hb => aL b
       (eU.mpr ⟨j, hj, min_le_right .., dH .., hb⟩)) hl a).mpr (aL a ha)
     rcases lt_or_gt_of_ne nE with h | h
     · have hi := (rN h hj).mp (h7 k g3 j g8 nE); rw [min_eq_left h.le, max_eq_right h.le] at aL eQ
       exact (h9 k g3 hk).elim (hi.1 · aL) fun ⟨r, l⟩ => hi.2.2 r.symm ⟨aL, eQ l⟩
     · have hi := (rN h hk).mp (h7 j g8 k g3 nE.symm)
       rw [min_eq_right h.le, max_eq_left h.le] at aL eQ
       exact (h9 k g3 hk).elim (hi.2.1 · aL) fun ⟨r, l⟩ => hi.2.2 r ⟨eQ l, aL⟩
    let lP (i : ℕ) := if natMem i J' then sF i else frz i
    let rP (i : ℕ) := if natMem i J' then pF i else frz i
    let rI := (range (P.length - 1 - j)).map (j + 1 + ·)
    let G := (range j).flatMap lP ++ pF j
    let H := sF j ++ rI.flatMap rP
    obtain ⟨fj, g4, k1⟩ : ∃ fj : (ω ^ ω ^ ((rj - 1 : ℕ) : Ordinal)).ToType → List ℕ,
     (∀ ξ, fj ξ ∈ atomLang tr P[j]) ∧ ∀ x1 x2, x1 < x2 → ∀ A B : List ℕ,
      A.length + B.length ≤ G.length + H.length → ¬ fj x2 <+ A ++ fj x1 ++ B := by
     cases e : P[j] with
     | inl _ => simp [rk, atomRank, e] at h4
     | inr t =>
       rcases t with ⟨K, p, p'⟩; obtain ⟨hK, hKq, hKr, hp, hp'⟩ := hP _ (e ▸ bP hj)
       have y3 : sccRank n q tr K = rj := by simp [rj, rk, atomRank, e]
       obtain ⟨fj, hm, ha⟩ := xRS n q (y3 ▸ hKr) hK hKq htn y3 hp hp' (G.length + H.length)
       exact ⟨fj, by simpa [atomLang, e] using hm, ha⟩
    let T1 := (ω ^ ω ^ ((rj - 1 : ℕ) : Ordinal)).ToType
    let β := evalExpPoly (oU rk P J')
    have y4 (ξ : T1) := ihm J' q3 (g1.erase j) (fun k h => jB k ((h3 k).mp h).1)
     (fun a ha b hb => h7 a ((h3 a).mp ha).1 b ((h3 b).mp hb).1)
     (fun i => if i = j then pF j ++ fj ξ ++ sF j else frz i) fun i hi hni a => by
      by_cases e : i = j
      · subst e; have hp := (pN i hi).2.2 h4; simp only [↓reduceIte, aP]
        exact ⟨fun h => Or.inl (Or.inl ((hp.2.1 a).mp h)), fun h => h.elim
         (fun h => h.elim (hp.2.1 a).mpr (mW htn P[i] (g4 ξ) a)) (hp.2.2 a).mpr⟩
      · simp only [e, ↓reduceIte]; exact g6 i hi (fun h => hni ((h3 i).mpr ⟨h, e⟩)) a
    let F (ξ : T1) := (y4 ξ).choose
    have hF (ξ : T1) : (∀ x i (_ : i < P.length),
     (i ∉ J' → F ξ x i = if i = j then pF j ++ fj ξ ++ sF j else frz i) ∧
     (i ∈ J' → ∃ v ∈ atomLang tr P[i], F ξ x i = pF i ++ v ++ sF i)) ∧
     ∀ x y, x < y → ¬ (range P.length).flatMap (F ξ y) <+ (range P.length).flatMap (F ξ x) :=
     (y4 ξ).choose_spec
    have q4 : evalExpPoly (oU rk P J) = β + ω ^ ((rj - 1 : ℕ) : Ordinal) := by
     rw [gK rk P g1 (dM.mpr ⟨fun h => ((h3 j).mp h).2 rfl, g1.erase j⟩)
      (fun k => by by_cases e : k = j <;> simp [h3, e, g8]),
      gC, show evalExpPoly (oU rk P [j]) =
       ω ^ ((rj - 1 : ℕ) : Ordinal) by
        simp [indexSetExp, getElem?_eq_getElem hj, h4, rj, expPolyInsert, evalExpPoly],
      oP]
     have gE : evalExpPoly (expPolyGe (oU rk P J') (rj - 1)) = β := by
      rw [← mU rk P h4]; refine aH (evalExpPoly ∘ oU rk P) (lJ.mpr fun k hk => ?_)
      obtain ⟨g3, _⟩ := (h3 k).mp hk; have y5 := (jB k g3).1
      rw [aK y5]; exact aU.mpr ((h9 k g3 y5).elim Nat.le_of_lt fun h => h.1.le)
     have nA : ∀ p : EP, expPolyNormal p → (∀ t ∈ p, rj - 1 ≤ t.1) →
      ordNAdd (evalExpPoly p) (ω ^ ((rj - 1 : ℕ) : Ordinal)) =
       evalExpPoly p + ω ^ ((rj - 1 : ℕ) : Ordinal) := fun p => by
      induction p with
      | nil => intro _ _; simp [evalExpPoly, kG]
      | cons a rs ir =>
        rcases a with ⟨d, c⟩; intro hp ha; obtain ⟨_, y6, y7⟩ := eE.mp hp; have q5 := gB y6 y7
        rcases cP (ha _ aC) with g | rfl
        · have he := ir y6 fun t m => ha t (aD _ m)
          rw [evalExpPoly, ← eJ c q5, oN, eJ c (he ▸ eD q5
            ((cG aX).mpr (iB.mpr g))), he, ← add_assoc, eJ c q5]
        · rcases rs with _ | ⟨b, _⟩
          · simpa [evalExpPoly, Nat.cast_add, mul_add] using
             qF ((rj - 1 : ℕ) : Ordinal) c 1
          · exact absurd (y7 b aC) (bJ (ha b (aD _ aC)))
     change ordNAdd β _ = β + _; rw [← gE]; exact nA _ (kY _ (eZ ..))
      fun _ h => aU.mp (aA.mp h).2
    obtain ⟨h6⟩ := jZ.mp (show type ((· < ·) : (ω ^ evalExpPoly (oU rk P J)).ToType → _ → Prop) =
     type (Prod.Lex ((· < ·) : T1 → T1 → Prop) ((· < ·) : (ω ^ β).ToType → _ → Prop)) by
     rw [type_prod_lex]; simp [T1, ← opow_add, q4])
    refine ⟨fun x => F (h6 x).1 (h6 x).2, fun x i hi => ?_, fun x y q1 hS => ?_⟩
    · obtain ⟨h1, h2⟩ := (hF (h6 x).1).1 (h6 x).2 i hi
      exact ⟨fun hn => by
        simpa [show i ≠ j from fun e => hn (e ▸ g8)] using h1 fun h => hn ((h3 i).mp h).1,
       fun hm => if e : i = j then by
        subst e; exact ⟨fj (h6 x).1, g4 _, by simpa using h1 fun h => ((h3 i).mp h).2 rfl⟩
       else h2 ((h3 i).mpr ⟨hm, e⟩)⟩
    · rcases e1 : h6 x with ⟨x1, y1⟩; rcases e2 : h6 y with ⟨x2, y2⟩
      have lX := e1 ▸ e2 ▸ h6.map_rel_iff.mpr q1
      change (range P.length).flatMap (F (h6 y).1 (h6 y).2) <+
       (range P.length).flatMap (F (h6 x).1 (h6 x).2) at hS
      rw [e1, e2] at hS
      cases lX with
      | right _ hη => exact (hF x1).2 y1 y2 hη hS
      | left _ _ hξ =>
        have k2 : range P.length = range j ++ [j] ++ rI := by
         rw [show P.length = j + 1 + (P.length - 1 - j) by omega, range_add, range_succ, aJ]
        have k3 (ξ η) : F ξ η j = pF j ++ fj ξ ++ sF j := by
         simpa using ((hF ξ).1 η j hj).1 fun h => ((h3 j).mp h).2 rfl
        have g5 {f g : ℕ → List ℕ} {ks : List ℕ} (h : ∀ i ∈ ks, f i <+ g i) :
         ks.flatMap f <+ ks.flatMap g := by
         induction ks with
         | nil => exact .slnil
         | cons i ks ik => exact (h i aC).append (ik fun k m => h k (aD _ m))
        have k7 (i : ℕ) (hi : i < j) : (∀ a, a ∈ al P[i] ↔ a ∈ lP i) ∧ lP i <+ F x2 y2 i := by
         have iP : i < P.length := by omega
         by_cases hm : i ∈ J'
         · obtain ⟨_, _, he⟩ := ((hF x2).1 y2 i iP).2 hm; simp only [lP, eH.mpr hm, ↓reduceIte, he]
           exact ⟨((pN i iP).2.2 (jB i ((h3 i).mp hm).1).2).2.2, dF ..⟩
         · simp only [lP, bG.mpr (mt eH.mp hm), aZ, ↓reduceIte]
           exact ⟨g6 i iP fun h => hm ((h3 i).mpr ⟨h, hi.ne⟩),
            by rw [((hF x2).1 y2 i iP).1 hm, if_neg hi.ne]⟩
        have k8 (i : ℕ) (h1 : j < i) (hi : i < P.length) :
         (∀ a, a ∈ al P[i] ↔ a ∈ rP i) ∧ rP i <+ F x2 y2 i := by
         by_cases hm : i ∈ J'
         · obtain ⟨_, _, he⟩ := ((hF x2).1 y2 i hi).2 hm
           simp only [rP, eH.mpr hm, ↓reduceIte, he, aJ]
           exact ⟨((pN i hi).2.2 (jB i ((h3 i).mp hm).1).2).2.1, jT ..⟩
         · simp only [rP, bG.mpr (mt eH.mp hm), aZ, ↓reduceIte]
           exact ⟨g6 i hi fun h => hm ((h3 i).mpr ⟨h, h1.ne'⟩),
            by rw [((hF x2).1 y2 i hi).1 hm, if_neg h1.ne']⟩
        have hGH : G ++ (fj x2 ++ H) <+ ((range j).flatMap (F x1 y1) ++ pF j) ++
         (fj x1 ++ sF j ++ rI.flatMap (F x1 y1)) := by
         have h1 : G ++ (fj x2 ++ H) <+ (range P.length).flatMap (F x2 y2) := by
          rw [k2]; simp only [flatMap_append, flatMap_singleton, k3, G, H, aJ]
          exact (g5 fun i h => (k7 i (aM.mp h)).2).append (.append (.refl _)
           (.append (.refl _) (.append (.refl _) (g5 fun i h => by
            obtain ⟨d, hd, rfl⟩ := aF.mp h; have := aM.mp hd
            exact (k8 _ (by omega) (by omega)).2))))
         simpa [k2, k3, append_assoc] using h1.trans hS
        let mkL (i : ℕ) : List ℕ × List ℕ :=
         (if natMem i J' then (F x1 y1 i).take ((F x1 y1 i).length - (sF i).length) else [], lP i)
        have hL2 : ((range j).map mkL).flatMap (fun t =>
          t.1 ++ t.2) = (range j).flatMap (F x1 y1) := by
         rw [jL]; refine lZ fun i hi => ?_
         have q6 := aM.mp hi; have iP : i < P.length := by omega
         by_cases hm : i ∈ J'
         · obtain ⟨_, _, he⟩ := ((hF x1).1 y1 i iP).2 hm
           dsimp only [mkL, lP]; rw [if_pos (eH.mpr hm), he, length_append, Nat.add_sub_cancel,
             take_left, if_pos (eH.mpr hm)]
         · simp [mkL, lP, Bool.eq_false_iff.mpr (mt eH.mp hm), ((hF x1).1 y1 i iP).1 hm, q6.ne]
        have t1 : fj x2 ++ H <+ G ++ (fj x1 ++ sF j ++ rI.flatMap (F x1 y1)) := by
         simpa [mkL, flatMap_map, G, append_assoc] using eB7 ((range j).map mkL) (pF j)
          (fj x2 ++ H) (fj x1 ++ sF j ++ rI.flatMap (F x1 y1))
          (fun _ ht => by
           obtain ⟨i, hi, rfl⟩ := aF.mp ht; have q6 := aM.mp hi; have iP : i < P.length := by omega
           by_cases hm : natMem i J' = true
           · change ∀ a ∈ (if natMem i J' = true then _ else _), _; rw [if_pos hm]; intro a ha
             have hm' := eH.mp hm; obtain ⟨v, hv, he⟩ := ((hF x1).1 y1 i iP).2 hm'
             rw [he, cQ, asc, take_left] at ha
             exact ((k7 i q6).1 a).mp ((aP.mp ha).elim
              (((pN i iP).2.2 (jB i ((h3 i).mp hm').1).2).2.1 a).mpr
              (mW htn P[i] hv a))
           · change ∀ a ∈ (if natMem i J' = true then _ else _), _; rw [if_neg hm]; exact fun _ h =>
              (bK h).elim)
          (fun L R v q7 he nE => by
           let k := L.length
           have k9 : k < j := by have := congrArg length he; simp at this; omega
           have hg : mkL k = (v, q7) := by
            simpa [k, k9, getElem?_append_right le_rfl] using congrArg (·[k]?) he
           rcases Prod.mk.inj hg with ⟨hv, rfl⟩
           have hm : k ∈ J' := dX fun h =>
            nE (by simp [← hv, Bool.eq_false_iff.mpr (mt eH.mp h)])
           obtain ⟨c, q8, k4⟩ := k0 k hm (by omega); obtain ⟨t, ht, y8, y9, g7⟩ := eU.mp q8
           rw [min_eq_left k9.le] at y8; rw [max_eq_right k9.le] at y9
           have hkt' : k < t := jF y8 fun e => k4 (e ▸ g7)
           refine ⟨c, mt ((k7 k k9).1 c).mpr k4, aP.mpr ?_⟩
           rcases cP y9 with lT | rfl
           · have h5 : t - (k + 1) < R.length := by have := congrArg length he; simp at this; omega
             have g2 := aH (·[t]?) he; rw [getElem?_map, getElem?_range lT, Option.map_some,
              getElem?_append_right (by omega), show t - L.length = t - (k + 1) + 1 by omega,
              getElem?_cons_succ, aK h5] at g2
             exact Or.inl (aQ.mpr ⟨mkL t, (Option.some.inj g2) ▸ bP h5, ((k7 t lT).1 c).mp g7⟩)
           · exact Or.inr ((((pN t ht).2.2 h4).2.1 c).mp g7))
          (by simpa [mkL, flatMap_map, hL2, G, append_assoc] using hGH)
        let mkR (i : ℕ) : List ℕ × List ℕ :=
         (if natMem i J' then (F x1 y1 i).drop (pF i).length else [], rP i)
        have hR2 : (rI.map mkR).flatMap (fun t => t.2 ++ t.1) = rI.flatMap (F x1 y1) := by
         rw [jL]; refine lZ fun i hi => ?_
         obtain ⟨d, hd, rfl⟩ := aF.mp hi; have := aM.mp hd
         have iP : j + 1 + d < P.length := by omega
         by_cases hm : j + 1 + d ∈ J'
         · obtain ⟨_, _, he⟩ := ((hF x1).1 y1 _ iP).2 hm
           simp [mkR, rP, eH.mpr hm, he, append_assoc]
         · simp [mkR, rP, Bool.eq_false_iff.mpr (mt eH.mp hm),
            ((hF x1).1 y1 _ iP).1 hm, show j + 1 + d ≠ j by omega]
        exact k1 x1 x2 hξ G H le_rfl (by
         simpa [mkR, flatMap_map, H, append_assoc] using eE5 (rI.map mkR) (sF j)
          (fj x2) (G ++ fj x1)
          (fun _ ht => by
           obtain ⟨_, hi, rfl⟩ := aF.mp ht; obtain ⟨d, hd, rfl⟩ := aF.mp hi
           have := aM.mp hd; have iP : j + 1 + d < P.length := by omega
           intro a ha; dsimp only [mkR] at ha; split_ifs at ha with hm; swap; · cases ha
           have hm' := eH.mp hm; obtain ⟨v, hv, he⟩ := ((hF x1).1 y1 _ iP).2 hm'
           rw [he, aJ, drop_left] at ha
           exact ((k8 _ (by omega) iP).1 a).mp ((aP.mp ha).elim (mW htn _ hv a)
            (((pN _ iP).2.2 (jB _ ((h3 _).mp hm').1).2).2.2 a).mpr))
          (fun L R v q7 he nE => by
           have hd : L.length < P.length - 1 - j := by
            have := congrArg length he; simp [rI] at this; omega
           let k := j + 1 + L.length; have z0 : k < P.length := by omega
           have hg : mkR k = (v, q7) := by
            simpa [rI, k, hd, getElem?_append_right le_rfl] using congrArg (·[L.length]?) he
           rcases Prod.mk.inj hg with ⟨hv, rfl⟩
           have hm : k ∈ J' := dX fun h =>
            nE (by simp [← hv, Bool.eq_false_iff.mpr (mt eH.mp h)])
           obtain ⟨c, q8, k4⟩ := k0 k hm z0; obtain ⟨t, ht, z1, z2, g7⟩ := eU.mp q8
           rw [min_eq_right (by omega)] at z1; rw [max_eq_left (by omega)] at z2
           have htk' : t < k := jF z2 fun e => k4 (e ▸ g7)
           refine ⟨c, mt ((k8 k (by omega) z0).1 c).mpr k4, aP.mpr ?_⟩
           rcases fD z1 with rfl | gT
           · exact Or.inl ((((pN j ht).2.2 h4).2.2 c).mp g7)
           · have h5 : t - (j + 1) < L.length := by omega
             have g2 := aH (·[t - (j + 1)]?) he
             simp only [rI, getElem?_map, getElem?_range (show t - (j + 1) < P.length - 1 - j by
               omega),
              Option.map_some, show j + 1 + (t - (j + 1)) = t by omega, getElem?_append_left h5,
              aK h5, Option.some.injEq] at g2
             exact Or.inr (aQ.mpr ⟨mkR t, by rw [g2]; exact bP h5, ((k8 t gT ht).1 c).mp g7⟩))
          (by simpa [mkR, flatMap_map, hR2, H, append_assoc] using t1))
 have z3 (g : ℕ → List ℕ) (hg : ∀ i (hi : i < P.length), g i ∈ atomLang tr P[i]) :
  (range P.length).flatMap g ∈ chainLang tr P := by
  have hf' : ∀ k, k ≤ P.length → (range k).flatMap g ∈ chainLang tr (P.take k) := fun k => by
   induction k with
   | zero => exact fun _ => by simp [chainLang, langConcat]
   | succ k ik =>
     intro hk; rw [range_succ, flatMap_append, flatMap_singleton, take_add_one,
      aK hk, Option.toList_some, kN]
     exact ⟨_, ik (le_of_lt hk), g k, by
       simpa [chainLang, langConcat, langAppend] using hg k hk, rfl⟩
  simpa using hf' P.length le_rfl
 let vJs := (range P.length).sublists.filter (isIndepClique al rk P)
 have aT : ∀ (Js : List (List ℕ)) (b : EP), (b = [] ∨ ∃ J ∈ vJs, b = oU rk P J) →
  (∀ X ∈ Js, X ∈ vJs) →
  let r := Js.foldl (fun a X => if expPolyLt a (oU rk P X) then oU rk P X else a) b
  r = [] ∨ ∃ J ∈ vJs, r = oU rk P J := fun Js => by
  induction Js with
  | nil => exact fun _ hb _ => hb
  | cons X Js ih =>
    intro b hb hJ; rw [bU]; split_ifs
    · exact ih _ (Or.inr ⟨X, hJ X aC, rfl⟩) fun Y m => hJ Y (aD _ m)
    · exact ih b hb fun Y m => hJ Y (aD _ m)
 rcases aT vJs [] (Or.inl rfl) (fun _ h => h) with h0 | ⟨J, g9, hJe⟩
 · change ω ^ evalExpPoly (vJs.foldl _ []) ≤ _; rw [h0]; change ω ^ (0 : Ordinal) ≤ _
   rw [opow_zero, ← gV (w := (range P.length).flatMap w0F)]
   exact gA (singleton_subset_iff.mpr (z3 w0F fun i hi => (pN i hi).1))
    (gM htn hP)
 · change ω ^ evalExpPoly (vJs.foldl _ []) ≤ _; rw [hJe]
   obtain ⟨z4, jC⟩ := aA.mp g9; simp only [isIndepClique, all_eq_true] at jC
   have jB (i : ℕ) (hi : i ∈ J) : ∃ hi : i < P.length, 0 < rk P[i] := by
    have hl := aM.mp ((mem_sublists.mp z4).subset hi); have hc := jC i hi; rw [aK hl, aY] at hc
    exact ⟨hl, aW.mp hc.1⟩
   obtain ⟨F, z5, hFa⟩ := q0 J.length J rfl (dQ.sublist (mem_sublists.mp z4)) jB
    (fun i hi j hj nE => by
     have hc := jC i hi; rw [aK (jB i hi).1, aY, all_eq_true] at hc
     simpa [Bool.eq_false_iff.mpr (nE ∘ beq_eq.mp)] using hc.2 j hj)
    w0F fun i hi _ a => ⟨(pN i hi).2.1 a, mW htn P[i] (pN i hi).1 a⟩
   exact mP (gM htn hP) _
    (fun x => (range P.length).flatMap (F x))
    (fun x => z3 (F x) fun i hi => if h : i ∈ J then
     let ⟨v, hv, he⟩ := (z5 x i hi).2 h; he ▸ ((pN i hi).2.2 (jB i h).2).1 v hv
     else (z5 x i hi).1 h ▸ (pN i hi).1) hFa

/-- Theorem 3 (Chain Triple Law): `forest = greedy = clique` and `o(L(P)) = ω ^ e(P)`. -/
theorem subwordOrdinal_chainLang (n q : ℕ) {tr : TransList} (htn : ∀ e ∈ tr, e.2.1 < n)
    {P : Chain} (hP : chainValid n q tr P) :
    chainForestExp n q tr P = chainGreedyExp n q tr P ∧
    chainCliqueExp n q tr P = chainGreedyExp n q tr P ∧
    subwordOrdinal (chainLang tr P) = ω ^ evalExpPoly (chainGreedyExp n q tr P) := by
 have h1 := chainForestExp_le_chainGreedyExp n q tr P; have h2 :=
   chainGreedyExp_le_chainCliqueExp n q tr P
 have h3 := clique_le_subwordOrdinal_chainLang n q htn hP; have h4 :=
   subwordOrdinal_chainLang_le_forest n q htn hP
 have h5 := (jS aX).mp (h3.trans h4); have fg := sW (wH ..) (nY ..) (aS h1 (h2.trans h5))
 exact ⟨fg, sW (wG ..) (nY ..) (aS (h5.trans h1) h2), aS (fg ▸ h4) (((jS aX).mpr h2).trans h3)⟩

private abbrev sCL := @subwordOrdinal_chainLang

/-! ## Section 5. Simple Word Products, Ideal Peeling, and NFA Condensation (Theorem 4) -/

abbrev WPAtom : Type := ℕ ⊕ List ℕ

abbrev WordProd : Type := List WPAtom
private abbrev WP := WordProd

def wpAtomLang : WPAtom → Set (List ℕ)
  | Sum.inl c => {[], [c]}
  | Sum.inr S => wordsOver S

def wpLang (W : WordProd) : Set (List ℕ) := langConcat (W.map wpAtomLang)

def wpValid (W : WordProd) : Prop :=
  ∀ A ∈ W, match A with | Sum.inl _ => True | Sum.inr S => S ≠ []

def chainToWP (n : ℕ) (tr : TransList) (P : Chain) : WordProd := P.map fun
    | Sum.inl c => Sum.inl c
    | Sum.inr (K, _, _) => Sum.inr (sccAlpha n tr K)
private theorem xE : ∀ A : WPAtom, [] ∈ wpAtomLang A
  | inl _ => Or.inl rfl
  | inr _ => (fun _ h => by cases h)
private theorem sA : ∀ W : WP, [] ∈ wpLang W
  | [] => rfl
  | A :: W => ⟨[], xE A, [], sA W, rfl⟩
private theorem vH : ∀ (A : WPAtom) {u v : List ℕ},
    v ∈ wpAtomLang A → u <+ v → u ∈ wpAtomLang A
  | inl c, u, v, hv, hS => by
    rcases hv with rfl | rfl
    · exact Or.inl (sublist_nil.mp hS)
    · rcases sublist_cons_iff.mp hS with h | ⟨t, rfl, ht⟩
      · exact Or.inl (sublist_nil.mp h)
      · rw [sublist_nil.mp ht]; exact Or.inr rfl
  | inr _, _, _, hv, hS => fun a ha => hv a (hS.subset ha)
private theorem kJ : ∀ (W : WP) {u v : List ℕ},
    v ∈ wpLang W → u <+ v → u ∈ wpLang W
  | [], u, v, hv, hS => by
    rw [cX.mp hv] at hS; exact sublist_nil.mp hS
  | A :: W, u, v, hv, hS => by
    obtain ⟨v1, hv1, v2, hv2, rfl⟩ := hv; obtain ⟨u1, u2, rfl, h1, h2⟩ := sublist_append_iff.mp hS
    exact ⟨u1, vH A hv1 h1, u2, kJ W hv2 h2, rfl⟩
private theorem yP {L1 L2 : Set (List ℕ)} :
    downClosure (oX L1 L2) = oX (downClosure L1) (downClosure L2) := by
 ext w; constructor
 · rintro ⟨_, ⟨v1, h0, v2, h3, rfl⟩, hS⟩; obtain ⟨u1, u2, rfl, h1, h2⟩ := sublist_append_iff.mp hS
   exact ⟨u1, ⟨v1, h0, h1⟩, u2, ⟨v2, h3, h2⟩, rfl⟩
 · rintro ⟨u1, ⟨v1, h0, h1⟩, u2, ⟨v2, h3, h2⟩, rfl⟩
   exact ⟨v1 ++ v2, ⟨v1, h0, v2, h3, rfl⟩, h1.append h2⟩

theorem downClosure_chainLang {n q : ℕ} {tr : TransList} (htn : ∀ e ∈ tr, e.2.1 < n) :
    ∀ {P : Chain},
      chainValid n q tr P → downClosure (chainLang tr P) = wpLang (chainToWP n tr P) ∧
       wpValid (chainToWP n tr P)
  | [], _ => ⟨by ext; simp [downClosure, chainLang, chainToWP, wpLang, langConcat], fun _ h =>
     (not_mem_nil h).elim⟩
  | A :: P, hP => by
    obtain ⟨ih, hv⟩ := downClosure_chainLang htn (P := P) fun B => hP B ∘ aD _
    have hA := hP A aC
    refine ⟨(yP (L1 := atomLang tr A)).trans ?_, fun B m => (aE.mp m).elim
     (fun e => by subst e; cases A with | inl => exact ⟨⟩ | inr x => exact nZ.mp hA.2.2.1) (hv B)⟩
    change langAppend _ (downClosure (chainLang tr _)) = _; rw [ih]; cases A with
    | inl c =>
      have : downClosure ({[c]} : Set _) = {[], [c]} := cZ fun _ =>
       ⟨fun ⟨_, h, s⟩ => vH (inl c) (Or.inr h) s, (·.elim (fun e => ⟨[c], rfl, e ▸ fF _⟩) fun e =>
         ⟨[c], rfl, e ▸ .refl _⟩)⟩
      exact aH (oX · _) this
    | inr x => exact aH (oX · _) (tW htn hA.1 hA.2.2.2.1 hA.2.2.2.2)
private abbrev dCL := @downClosure_chainLang

theorem wpLang_directed : ∀ (W : WordProd) (us : List (List ℕ)), (∀ u ∈ us, u ∈ wpLang W) →
    ∃ w ∈ wpLang W, ∀ u ∈ us, u <+ w
  | [], _, h => ⟨[], rfl, fun _ m => cX.mp (h _ m) ▸ .slnil⟩
  | A :: W, [], _ => ⟨[], sA _, by simp⟩
  | A :: W, u :: us, h => by
    obtain ⟨x1, h0, x2, hx2, rfl⟩ := h u aC
    obtain ⟨y, hy, ha⟩ := wpLang_directed (A :: W) us fun v m => h v (aD _ m)
    obtain ⟨y1, h1, y2, hy2, rfl⟩ := hy
    obtain ⟨z, hz, h2⟩ := wpLang_directed W [x2, y2] (fun t m => by
      simp only [aE, bK, or_false] at m; rcases m with rfl | rfl <;> assumption)
    have ⟨s1, s2⟩ : x2 <+ z ∧ y2 <+ z := ⟨h2 _ mem_cons_self, h2 _ (by simp)⟩
    cases A with
    | inl c =>
      have sc {t} (ht : t = [] ∨ t = [c]) : t <+ [c] := ht.elim (· ▸ fF _) (· ▸ .refl _)
      exact ⟨c :: z, ⟨[c], Or.inr rfl, z, hz, rfl⟩, fun v m => (aE.mp m).elim
       (· ▸ (sc h0).append s1) fun m => (ha v m).trans ((sc h1).append s2)⟩
    | inr S => exact ⟨(x1 ++ y1) ++ z, ⟨_, fun a m => (aP.mp m).elim (h0 a) (h1 a), z, hz, rfl⟩,
       fun v m => (aE.mp m).elim (· ▸ (jT ..).append s1)
        fun m => (ha v m).trans ((dF ..).append s2)⟩

theorem wpLang_prime (W : WordProd) (Qs : List WordProd) (hn : ∀ Q ∈ Qs, ¬ wpLang W ⊆ wpLang Q) :
    ∃ w ∈ wpLang W, ∀ Q ∈ Qs, w ∉ wpLang Q := by
 have hx (Q : WP) : ∃ u ∈ wpLang W, Q ∈ Qs → u ∉ wpLang Q :=
  by classical exact if h : Q ∈ Qs then let ⟨u, a, b⟩ := not_subset.mp (hn Q h);
                                        ⟨u, a, fun _ => b⟩ else ⟨[], sA W, (False.elim <| h ·)⟩
 obtain ⟨w, hw, ha⟩ := wpLang_directed W (Qs.map fun Q => (hx Q).choose) fun _ m => by
  obtain ⟨Q, _, rfl⟩ := aF.mp m; exact (hx Q).choose_spec.1
 exact ⟨w, hw, fun Q hQ m => (hx Q).choose_spec.2 hQ (kJ Q m (ha _ (cU hQ)))⟩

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
private theorem wpSubsetAux_iff : ∀ (fuel : ℕ) (P Q : WordProd), P.length + Q.length ≤ fuel →
    wpValid P → (wpSubsetAux fuel P Q = true ↔ wpLang P ⊆ wpLang Q)
  | _, [], Q, _, _ => by
    simp only [wpSubsetAux, true_iff]; exact fun _ h => Set.mem_singleton_iff.mp h ▸ sA Q
  | _, Sum.inl c :: P, [], _, _ => by
    simp only [wpSubsetAux, Bool.false_eq_true, false_iff, Set.not_subset]
    exact ⟨[c], ⟨[c], Or.inr rfl, [], sA P, rfl⟩, fun h => by cases h⟩
  | _, Sum.inr S :: P, [], _, hP => by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hP _ List.mem_cons_self)
    simp only [wpSubsetAux, Bool.false_eq_true, false_iff, Set.not_subset]
    exact ⟨[a], ⟨[a], fun _ m => List.mem_singleton.mp m ▸ ha, [], sA P, rfl⟩, fun h => by cases h⟩
  | 0, _ :: _, _ :: _, hf, _ => by simp at hf
  | fuel + 1, A :: P, B :: Q, hf, hP => by
    have hP' : wpValid P := fun X m => hP X (List.mem_cons_of_mem _ m)
    have hsk : ∀ {X}, X ⊆ wpLang Q → X ⊆ wpLang (B :: Q) :=
     fun h w hw => ⟨[], xE B, w, h hw, rfl⟩
    have h1 : P.length + (B :: Q).length ≤ fuel := by simp at hf ⊢; omega
    have h2 : (A :: P).length + Q.length ≤ fuel := by simp at hf ⊢; omega
    have h0 : P.length + Q.length ≤ fuel := by simp at hf ⊢; omega
    have hrej : ∀ {c u v}, (∀ x ∈ wpAtomLang B, ∀ z, x ++ z = c :: u ++ v → x = []) →
     c :: u ∈ wpAtomLang A → u ∈ wpAtomLang A → v ∈ wpLang P →
     wpLang (A :: P) ⊆ wpLang (B :: Q) → u ++ v ∈ wpLang Q := by
     intro c u v h5 hcu hu hv h; obtain ⟨x, hx, z, hz, he⟩ := h ⟨c :: u, hcu, v, hv, rfl⟩
     rw [h5 x hx z he, nil_append] at he; exact kJ Q hz (he ▸ jM c (u ++ v))
    cases A with
    | inl c =>
      have h3 : wpLang (inl c :: P) ⊆ wpLang (B :: Q) →
       (∀ x ∈ wpAtomLang B, ∀ z w, x ++ z = c :: w → x = []) →
       wpLang (inl c :: P) ⊆ wpLang Q := fun h h5 _ ⟨u, hu, v, hv, eu⟩ => by
       subst eu; obtain ⟨x, hx, z, hz, he⟩ := h ⟨[c], Or.inr rfl, v, hv, rfl⟩
       rw [h5 x hx z v he, nil_append] at he
       exact hu.elim (fun e => e ▸ kJ Q hz (he ▸ jM c v))
        fun e => e ▸ he ▸ hz
      cases B with
      | inl d =>
        by_cases cD : c = d
        · subst cD; simp only [wpSubsetAux, bF.mpr rfl, ↓reduceIte, wpSubsetAux_iff fuel P Q h0 hP']
          exact ⟨fun h _ ⟨u, hu, v, hv, e⟩ => ⟨u, hu, v, h hv, e⟩, fun h w hw => by
           obtain ⟨u, rfl | rfl, v, hv, he⟩ := h ⟨[c], Or.inr rfl, w, hw, rfl⟩
           · exact kJ Q hv (by simp only [nil_append, sng] at he; rw [he]; exact jM c w)
           · simp only [sng, List.cons.injEq] at he; rwa [← he.2]⟩
        · simp only [wpSubsetAux, sH cD, aZ, ↓reduceIte, wpSubsetAux_iff fuel _ Q h2 hP]
          exact ⟨hsk, fun h => h3 h fun _ hx _ _ he => hx.resolve_right fun e =>
           cD (List.cons.inj (e ▸ he)).1.symm⟩
      | inr T =>
        by_cases hc : c ∈ T
        · simp only [wpSubsetAux, eH.mpr hc, ↓reduceIte, wpSubsetAux_iff fuel P _ h1 hP']
          exact ⟨fun h _ ⟨u, hu, v, hv, e⟩ => let ⟨x, hx, z, hz, e'⟩ := h hv
           ⟨u ++ x, fun a m => (aP.mp m).elim
            (fun mu => bC.mp (hu.resolve_left (fun z => by cases z ▸ mu) ▸ mu) ▸ hc)
            (hx a), z, hz, e ▸ e' ▸ aJ ..⟩,
           fun h w hw => h ⟨[], Or.inl rfl, w, hw, rfl⟩⟩
        · simp only [wpSubsetAux, bG.mpr (hc ∘ eH.mp), aZ,
           ↓reduceIte, wpSubsetAux_iff fuel _ Q h2 hP]
          exact ⟨hsk, fun h => h3 h fun x hx _ _ he => by
           cases x with | nil => rfl | cons b _ => exact (hc ((List.cons.inj he).1 ▸ hx b aC)).elim⟩
    | inr S =>
      cases B with
      | inl d =>
        obtain ⟨a, ha⟩ := fX _ (hP _ aC); simp only [wpSubsetAux, wpSubsetAux_iff fuel _ Q h2 hP]
        refine ⟨hsk, fun h _ hw => ?_⟩; obtain ⟨u, hu, v, hv, rfl⟩ := hw
        obtain ⟨_, rfl | rfl, z, hz, he⟩ := h ⟨a :: u,
         fun b m => (aE.mp m).elim (· ▸ ha) (hu b), v, hv, rfl⟩
        · exact kJ Q hz (by simp only [nil_append, iE] at he; rw [he]; exact jM a _)
        · simp only [iE, List.cons.injEq] at he; rwa [← he.2]
      | inr T =>
        by_cases h4 : ∀ a ∈ S, a ∈ T
        · simp only [wpSubsetAux, nM.mpr h4, ↓reduceIte, wpSubsetAux_iff fuel P _ h1 hP']
          exact ⟨fun h _ ⟨u, hu, v, hv, e⟩ => let ⟨x, hx, z, hz, e'⟩ := h hv
           ⟨u ++ x, fun a m => (aP.mp m).elim (fun m => h4 a (hu a m)) (hx a),
            z, hz, e ▸ e' ▸ aJ ..⟩,
           fun h w hw => h ⟨[], fun _ m => (bK m).elim, w, hw, rfl⟩⟩
        · simp only [wpSubsetAux, bG.mpr (h4 ∘ nM.mp), aZ,
           ↓reduceIte, wpSubsetAux_iff fuel _ Q h2 hP]
          push Not at h4; obtain ⟨a, haS, haT⟩ := h4
          exact ⟨hsk, fun h _ ⟨u, hu, v, hv, e⟩ => e ▸ hrej (fun x hx _ he => by
           cases x with | nil => rfl | cons b _ =>
            exact (haT ((List.cons.inj he).1 ▸ hx b aC)).elim)
           (fun b m => (aE.mp m).elim (· ▸ haS) (hu b)) hu hv h⟩

theorem wpSubset_iff {P Q : WordProd} (hP : wpValid P) :
    wpSubset P Q = true ↔ wpLang P ⊆ wpLang Q :=
  wpSubsetAux_iff (P.length + Q.length) P Q le_rfl hP
private abbrev rU := @wpSubset_iff

def wpEquiv (P Q : WordProd) : Bool := wpSubset P Q && wpSubset Q P

def expPolyEq (p q : ExpPoly) : Bool := !expPolyLt p q && !expPolyLt q p

theorem wpEquiv_iff {P Q : WordProd} (hP : wpValid P) (hQ : wpValid Q) :
    wpEquiv P Q = true ↔ wpLang P = wpLang Q := by
 simp only [wpEquiv, aY, rU hP, rU hQ]
 exact ⟨fun ⟨h1, h2⟩ => Set.Subset.antisymm h1 h2, fun h => ⟨h.subset, h.superset⟩⟩
private abbrev wEi := @wpEquiv_iff
private theorem vW {p q : EP} (hp : expPolyNormal p) (hq : expPolyNormal q) :
    expPolyEq p q = true ↔ p = q := by
 simp only [expPolyEq, aY, Bool.not_eq_true']
 have h1 : expPolyLt p q = false ↔ evalExpPoly q ≤ evalExpPoly p := by
  rw [← Bool.not_eq_true, eW hp hq, not_lt]
 have h2 : expPolyLt q p = false ↔ evalExpPoly p ≤ evalExpPoly q := by
  rw [← Bool.not_eq_true, eW hq hp, not_lt]
 rw [h1, h2]
 exact ⟨fun ⟨h1, h2⟩ => sW hp hq (aS h2 h1),
  fun h => by subst h; exact ⟨le_rfl, le_rfl⟩⟩

abbrev IdealClass : Type := WordProd × ExpPoly
private abbrev IC := IdealClass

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
private theorem yT {B : Type} (xs : List B) (f : B → Set (List ℕ)) {a : Ordinal}
    (hb : ∀ x ∈ xs, oZ (f x)) (hl : ∀ x ∈ xs, subwordOrdinal (f x) < ω ^ a) :
    subwordOrdinal (⋃ x ∈ xs, f x) < ω ^ a := by
 induction xs with
 | nil => simp [gF, opow_pos _ omega0_pos]
 | cons x xs ix =>
   simp only [aE, iUnion_iUnion_eq_or_left]
   exact (kA (hb x aC) (sX xs f (hb · ∘ aD _))).trans_lt
    (eD (hl x aC) (ix (hb · ∘ aD _) (hl · ∘ aD _)))
private theorem eB8 {B : Type} (sc : B → ℕ) :
    ∀ xs : List B, xs ≠ [] → ∃ m ∈ xs, ∀ x ∈ xs, sc x ≤ sc m
  | [], h => (h rfl).elim
  | [x], _ => ⟨x, aC, fun _ h => mem_singleton.mp h ▸ le_rfl⟩
  | x :: y :: ys, _ =>
    let ⟨b, hb, hm⟩ := eB8 sc (y :: ys) (jH y ys)
    if h : sc b ≤ sc x then ⟨x, aC, fun z hz =>
     (aE.mp hz).elim (· ▸ le_rfl) fun m => (hm z m).trans h⟩
    else ⟨b, aD x hb, fun z hz =>
     (aE.mp hz).elim (fun e => by subst e; omega) (hm z)⟩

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
        subwordOrdinal (⋃ c ∈ cs, fam c) = evalOrdCNF (peelClassesAux fuel cs)
  | 0, cs, hl, _, _, _, _ => by
    simp [eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl), peelClassesAux, ordCNFNormal,
     evalOrdCNF, gF]
  | _ + 1, [], _, _, _, _, _ =>
    by simp [peelClassesAux, ordCNFNormal, evalOrdCNF, gF]
  | fuel + 1, c0 :: cs0, hlen, hval, hpw, fam, hfam => by
    let cs := c0 :: cs0; let e := maxClassExp cs
    let emax := cs.filter fun c => expPolyEq c.2 e
    let rem := cs.filter fun c => !emax.any fun m => wpSubset c.1 m.1
    change ordCNFNormal ((e, emax.length) :: peelClassesAux fuel rem) ∧
     (∀ t ∈ (e, emax.length) :: peelClassesAux fuel rem, ∃ c ∈ cs, t.1 = c.2) ∧
     subwordOrdinal (⋃ c ∈ cs, fam c) = evalOrdCNF ((e, emax.length) :: peelClassesAux fuel rem)
    have hmx : ∀ (xs : List IdealClass) (b : ExpPoly),
     (b = [] ∧ xs ≠ [] ∨ ∃ m ∈ cs, b = m.2) → expPolyNormal b → (∀ x ∈ xs, x ∈ cs) →
     let r := xs.foldl (fun a c => if expPolyLt a c.2 then c.2 else a) b
     (∃ m ∈ cs, r = m.2) ∧ expPolyNormal r ∧ evalExpPoly b ≤ evalExpPoly r ∧
      ∀ x ∈ xs, evalExpPoly x.2 ≤ evalExpPoly r := fun xs => by
     induction xs with
     | nil => exact fun _ hb hn _ => ⟨hb.resolve_left (·.2 rfl), hn, le_rfl, by simp⟩
     | cons x xs ih =>
       intro b hb hbn hxs; have hxc := hxs x mem_cons_self; have hxn := (hval x hxc).2
       by_cases hl : expPolyLt b x.2 = true
       · simp only [foldl_cons, hl, ↓reduceIte]
         obtain ⟨⟨cm, hcm, hce⟩, r2, r3, r4⟩ :=
           ih x.2 (Or.inr ⟨x, hxc, rfl⟩) hxn (fun y m => hxs y (mem_cons_of_mem _ m))
         exact ⟨⟨cm, hcm, hce⟩, r2, ((eW hbn hxn).mp hl).le.trans r3,
          fun y m => (mem_cons.mp m).elim (fun e => e ▸ r3) (r4 y)⟩
       · have hw : ∃ m ∈ cs, b = m.2 := hb.elim (fun ⟨eb, _⟩ => ⟨x, hxc, by
          subst eb; rcases ex : x.2 with _ | _
          · rfl
          · exact (hl (by simp [ex, expPolyLt])).elim⟩) id
         obtain ⟨r1, r2, r3, r4⟩ := ih b (Or.inr hw) hbn (fun y m => hxs y (mem_cons_of_mem _ m))
         simp only [foldl_cons, hl, Bool.false_eq_true, ↓reduceIte]; obtain ⟨cm, hcm, hce⟩ := r1
         exact ⟨⟨cm, hcm, hce⟩, r2, r3, fun y m => (mem_cons.mp m).elim (fun e => e ▸
          (le_of_not_gt (hl ∘ (eW hbn hxn).mpr)).trans r3) (r4 y)⟩
    have hne : cs ≠ [] := cons_ne_nil c0 cs0
    obtain ⟨⟨cm, hcm, hcme⟩, hen, _, hemax⟩ := hmx cs [] (Or.inl ⟨rfl, hne⟩) trivial fun _ h => h
    have hcm_e : cm ∈ emax := mem_filter.mpr ⟨hcm, (vW (hval cm hcm).2 hen).mpr hcme.symm⟩
    have hself {c} (hc : c ∈ cs) : wpSubset c.1 c.1 = true :=
      (wpSubset_iff (hval c hc).1).mpr Subset.rfl
    have hrl : rem.length ≤ fuel := le_of_lt_succ ((vU hcm
     (by rw [Bool.not_eq_false', any_eq_true]; exact ⟨cm, hcm_e, hself hcm⟩)).trans_le hlen)
    have hrs {c} (h : c ∈ rem) : c ∈ cs := (mem_filter.mp h).1
    have hlt_of {c} (hc : c ∈ cs) (hne : expPolyEq c.2 e = false) : evalExpPoly c.2 < evalExpPoly e
      :=
     lt_of_le_of_ne (hemax c hc) fun q => Bool.false_ne_true (hne.symm.trans
      ((vW (hval c hc).2 hen).mpr (sW (hval c hc).2 hen q)))
    obtain ⟨hrnf, hrsrc, hreq⟩ := peelClassesAux_spec fuel rem hrl (fun _ h => hval _ (hrs h))
     (hpw.filter _) fam fun _ h => hfam _ (hrs h)
    have hall_lt (t) (ht : t ∈ peelClassesAux fuel rem) : expPolyLt t.1 e = true := by
     obtain ⟨c, hc, htc⟩ := hrsrc t ht; rw [htc]
     refine (eW (hval c (hrs hc)).2 hen).mpr (hlt_of (hrs hc) (bG.mpr fun q => ?_))
     exact any_eq_false.mp (bG.mpr fun h => by have := (aA.mp hc).2; rw [h] at this; cases this) c
      (aA.mpr ⟨hrs hc, q⟩) (hself (hrs hc))
    refine ⟨⟨hen, length_pos_of_mem hcm_e, hrnf, hall_lt⟩,
     fun t ht => (aE.mp ht).elim (· ▸ ⟨cm, hcm, hcme⟩) fun h =>
      let ⟨c, hc, q⟩ := hrsrc t h; ⟨c, hrs hc, q⟩, aS ?_ ?_⟩
    · let sb (m : IC) := cs.filter fun c => !expPolyEq c.2 e && wpSubset c.1 m.1
      let B (m : IC) := fam m ∪ ⋃ c ∈ sb m, fam c
      have bB (m) (hm : m ∈ emax) : oZ (B m) := eC9 (hfam m (aA.mp hm).1).1
       (sX _ fam fun c h => (hfam c (aA.mp h).1).1)
      have bE {m} (hm : m ∈ emax) : subwordOrdinal (B m) ≤ ω ^ evalExpPoly e := by
       obtain ⟨mC, h6⟩ := aA.mp hm; obtain ⟨mB, mD, mL, L0, lS, lD, _⟩ := hfam m mC
       rw [(vW (hval m mC).2 hen).mp h6] at mL; refine gZ (bB m hm) fun x hx => ?_
       obtain ⟨xh, xH, xX⟩ : x ∈ downClosure L0 := lD.symm ▸ hx.elim (fun h => mD ⟨x, h, .refl x⟩)
        fun h => by
         obtain ⟨c, hs, hxc⟩ := bZ.mp h; obtain ⟨cC, cF⟩ := aA.mp hs
         exact (rU (hval c cC).1).mp (aY _ _ |>.mp cF).2 ((hfam c cC).2.1 ⟨x, hxc, .refl x⟩)
       have bS := sX (sb m) fam fun c h => (hfam c (aA.mp h).1).1
       have bN : oZ (oY (fam m) xh) := qD (fun _ h => h.1) mB
       exact ((gA (fun _ h0 => h0.1.elim (fun h => Or.inl ⟨h, h0.2 ∘ xX.trans⟩) Or.inr)
        (eC9 bN bS)).trans (kA bN bS)).trans_lt
        (eD ((nJ mB (lS xH)).trans_le mL)
         (yT (sb m) fam (fun c h => (hfam c (aA.mp h).1).1) fun c h => by
          obtain ⟨cC, cF⟩ := aA.mp h
          exact (hfam c cC).2.2.1.trans_lt ((cG aX).mpr
           (hlt_of cC (Bool.eq_false_iff.mpr fun q => by simp [q] at cF)))))
      have hBm : ∀ ms : List IC, (∀ m ∈ ms, m ∈ emax) →
       subwordOrdinal (⋃ m ∈ ms, B m) ≤ ω ^ evalExpPoly e * (ms.length : Ordinal) := fun ms => by
       induction ms with
       | nil => simp [gF]
       | cons m ms im =>
         intro hm; simp only [aE, iUnion_iUnion_eq_or_left, bV]
         exact (kA (bB m (hm m aC)) (sX ms B (fun x h => bB x (hm x (aD _ h))))).trans
          (((mA (bE (hm m aC)) _).trans (gU _ (im (hm · ∘ aD _)))).trans_eq (eY _ ms.length))
      have h3 := sX emax B bB; have h4 := sX rem fam fun _ h => (hfam _ (hrs h)).1
      refine ((gA (fun w hw => ?_) (eC9 h3 h4)).trans (kA h3 h4)).trans
       ((by rw [hreq]; exact uQ (hBm emax fun _ h => h) le_rfl : ordNAdd _ _ ≤ _).trans_eq
        (eJ emax.length (qR hrnf fun t ht =>
         let ⟨c, hc, q⟩ := hrsrc t ht
         (eW (q ▸ (hval c (hrs hc)).2) hen).mp (hall_lt t ht))))
      obtain ⟨c, cC, h7⟩ := bZ.mp hw; by_cases h1 : expPolyEq c.2 e = true
      · exact Or.inl (dY (aA.mpr ⟨cC, h1⟩) (Or.inl h7))
      · by_cases h2 : (emax.any fun m => wpSubset c.1 m.1) = true
        · obtain ⟨m, hm, hs⟩ := any_eq_true.mp h2
          exact Or.inl (mem_biUnion hm (Or.inr (mem_biUnion (mem_filter.mpr ⟨cC, by simp [h1,
            hs]⟩) h7)))
        · exact Or.inr (mem_biUnion (mem_filter.mpr ⟨cC, by simp [h2]⟩) h7)
    · let L := ⋃ c ∈ cs, fam c; have h5 := sX cs fam fun c h => (hfam c h).1
      have hch : ∀ (k : ℕ) (ms : List IC), ms.length = k →
       ms.Pairwise (fun x y => wpLang x.1 ≠ wpLang y.1) → (∀ m ∈ ms, m ∈ emax) →
       ω ^ evalExpPoly e * (k : Ordinal) ≤ subwordOrdinal { w ∈ L | ∃ m ∈ ms, w ∈ wpLang m.1 } := by
       intro k; induction k with
       | zero => simp
       | succ k ik =>
         intro ms hlm hpm sM
         obtain ⟨m, hm, sC⟩ := eB8 (fun m : IC => (ms.filter (wpSubset ·.1 m.1)).length)
          ms (jQ (by omega))
         obtain ⟨m1, m2, rfl⟩ := append_of_mem hm; let rs := m1 ++ m2
         have mR {x} (h : x ∈ rs) : x ∈ m1 ++ m :: m2 :=
           by rcases mem_append.mp h with h | h <;> simp [h]
         obtain ⟨p1, p2, p12⟩ := pairwise_append.mp hpm
         obtain ⟨wm, wM, aV⟩ := wpLang_prime m.1 (rs.map Prod.fst) fun _ hQ => by
          obtain ⟨x, hx, rfl⟩ := aF.mp hQ; intro sU
          have hv {y} (h : y ∈ m1 ++ m :: m2) : wpValid y.1 := (hval y (aA.mp (sM y h)).1).1
          have hne : wpLang m.1 ≠ wpLang x.1 :=
           (aP.mp hx).elim (fun h => (p12 x h m aC).symm) ((cS.mp p2).1 x)
          exact bJ (sC x (mR hx)) (zU (c := x)
           (p := (wpSubset ·.1 m.1)) (q := (wpSubset ·.1 x.1))
           (bG.mpr fun h => hne (Subset.antisymm sU ((rU (hv (mR hx))).mp h)))
           ((rU (hv (mR hx))).mpr Subset.rfl) (mR hx) fun y hy h =>
            (rU (hv hy)).mpr (((rU (hv hy)).mp h).trans sU))
         obtain ⟨mC, h6⟩ := mem_filter.mp (sM m (by simp))
         obtain ⟨mB, _, _, L0, lS, lD, lO⟩ := hfam m mC; rw [(vW (hval m mC).2 hen).mp h6] at lO
         rw [Nat.cast_succ, dG]
         exact (add_le_add (ik rs (by simp [rs] at hlm ⊢; omega)
          (pairwise_append.mpr ⟨p1, (cS.mp p2).2, fun a ha b hb => p12 a ha b (aD _ hb)⟩)
          fun _ h => sM _ (mR h))
          (tA (qD lS mB) lO (lD ▸ wM) ▸ gA
           (fun v ⟨hv, wv⟩ => ⟨⟨mem_biUnion mC (lS hv), m, by simp, lD ▸ ⟨v, hv, .refl v⟩⟩,
            fun ⟨_, x, hx, vx⟩ => aV x.1 (cU hx) (kJ x.1 vx wv)⟩)
           (qD (fun _ h => h.1.1) h5))).trans
          (qK (qD (fun _ h => h.1) h5) (fun _ ⟨hw, x, hx, wx⟩ => ⟨hw, x, mR hx, wx⟩)
           fun _ ⟨_, x, hx, ux⟩ _ ⟨⟨vL, _⟩, nv⟩ s => nv ⟨vL, x, hx, kJ x.1 ux s⟩)
      have aV (c) (hc : c ∈ rem) : ∃ z ∈ wpLang c.1, ∀ m ∈ emax, z ∉ wpLang m.1 := by
       have hn := any_eq_false.mp (bG.mpr fun h => by
         have := (aA.mp hc).2; rw [h] at this; cases this)
       obtain ⟨z, hz, ha⟩ := wpLang_prime c.1 (emax.map Prod.fst) fun _ hQ => by
        obtain ⟨m, hm, rfl⟩ := aF.mp hQ; exact hn m hm ∘ (rU (hval c (hrs hc)).1).mpr
       exact ⟨z, hz, fun m hm => ha m.1 (cU hm)⟩
      classical
      let zOf (c : IC) := if h : c ∈ rem then (aV c h).choose else []
      have hrem' := (peelClassesAux_spec fuel rem hrl (fun _ h => hval _ (hrs h)) (hpw.filter _)
       (fun c => { v ∈ fam c | zOf c <+ v }) fun c hc => by
        have hz : zOf c ∈ wpLang c.1 := by simpa [zOf, hc] using (aV c hc).choose_spec.1
        obtain ⟨h8, cK, h9, L0, lS, lD, lO⟩ := hfam c (hrs hc)
        refine ⟨qD (fun _ h => h.1) h8, fun _ ⟨v, hv, s⟩ => cK ⟨v, hv.1, s⟩,
         (gA (fun _ h => h.1) h8).trans h9, { v ∈ L0 | zOf c <+ v },
         fun _ h => ⟨lS h.1, h.2⟩, cZ fun u => ⟨fun ⟨v, hv, s⟩ => lD ▸ ⟨v, hv.1, s⟩, fun hu => ?_⟩,
         tA (qD lS h8) lO (lD ▸ hz)⟩
        obtain ⟨y, hy, ha⟩ := wpLang_directed c.1 [u, zOf c] fun x hx =>
         (aE.mp hx).elim (· ▸ hu) (mem_singleton.mp · ▸ hz)
        obtain ⟨v, hv, yv⟩ := lD ▸ hy
        exact ⟨v, ⟨hv, (ha _ (by simp)).trans yv⟩, (ha u mem_cons_self).trans yv⟩).2.2
      exact (_root_.add_le_add (hch emax.length emax rfl (hpw.filter _) fun _ h => h)
       (hrem' ▸ gA (fun v hv => by
        obtain ⟨c, hc, vf, zv⟩ := bZ.mp hv; simp only [zOf, dif_pos hc] at zv
        exact ⟨dY (hrs hc) vf, fun ⟨_, m, hm, vm⟩ =>
         (aV c hc).choose_spec.2 m hm (kJ m.1 vm zv)⟩) (qD (fun _ h => h.1) h5))).trans
       (qK h5 (fun _ h => h.1) fun _ ⟨_, m, hm, um⟩ _ ⟨vL, nv⟩ s => nv ⟨vL, m, hm, kJ m.1 um s⟩)
private abbrev pCS := @peelClassesAux_spec

theorem subwordOrdinal_merge_peel {β : Type} (xs : List β) (toW : β → WordProd)
    (toE : β → ExpPoly) (toL : β → Set (List ℕ))
    (hsp : ∀ x ∈ xs, wpValid (toW x) ∧ expPolyNormal (toE x) ∧ BddAlpha (toL x) ∧
      downClosure (toL x) = wpLang (toW x) ∧ subwordOrdinal (toL x) = ω ^ evalExpPoly (toE x)) :
    let out := peelClasses (mergeIdealClasses (xs.map fun x => (toW x, toE x)))
    ordCNFNormal out ∧ subwordOrdinal (⋃ x ∈ xs, toL x) = evalOrdCNF out := by
 let P (a : List IC) := (∀ c ∈ a, wpValid c.1 ∧ expPolyNormal c.2) ∧
  a.Pairwise (fun x y => wpLang x.1 ≠ wpLang y.1)
 have h3 : ∀ W e (a : List IC), wpValid W → expPolyNormal e → P a →
  let r := insertIdealClass W e a
  P r ∧ (∀ c ∈ a, ∃ c' ∈ r, wpLang c'.1 = wpLang c.1 ∧ evalExpPoly c.2 ≤ evalExpPoly c'.2) ∧
  (∃ c' ∈ r, wpLang c'.1 = wpLang W ∧ evalExpPoly e ≤ evalExpPoly c'.2) ∧
  ∀ c' ∈ r, c' ∈ a ∨ wpLang c'.1 = wpLang W ∧ c'.2 = e := by
  intro W e a hW he; induction a with
  | nil => exact fun _ => ⟨⟨fun _ h => mem_singleton.mp h ▸ ⟨hW, he⟩, pairwise_singleton ..⟩,
     by simp, ⟨(W, e), mem_singleton_self _, rfl, le_rfl⟩, fun _ h =>
         mem_singleton.mp h ▸ Or.inr ⟨rfl, rfl⟩⟩
  | cons hd tl ih =>
    rcases hd with ⟨W', e'⟩; rintro ⟨ha, hp⟩
    obtain ⟨hW', he'⟩ := ha _ aC; obtain ⟨p1, p2⟩ := cS.mp hp
    dsimp only [insertIdealClass]; by_cases hq : wpEquiv W W' = true
    · rw [if_pos hq]; have h6 := (wEi hW hW').mp hq
      let em := if expPolyLt e' e then e else e'
      have h4 : expPolyNormal em ∧ evalExpPoly e' ≤ evalExpPoly em ∧
        evalExpPoly e ≤ evalExpPoly em := by
       dsimp [em]; split_ifs with l
       · exact ⟨he, ((eW he' he).mp l).le, le_rfl⟩
       · exact ⟨he', le_rfl, fG (l ∘ (eW he' he).mpr)⟩
      exact ⟨⟨fun c h => (aE.mp h).elim (· ▸ ⟨hW', h4.1⟩) (ha c ∘ aD _), cS.mpr ⟨p1, p2⟩⟩,
       fun c h => (aE.mp h).elim (· ▸ ⟨(W', em), aC, rfl, h4.2.1⟩)
        fun m => ⟨c, aD _ m, rfl, le_rfl⟩,
       ⟨(W', em), aC, h6.symm, h4.2.2⟩,
       fun c h => (aE.mp h).elim (fun r => by
        subst r; dsimp [em]; split_ifs <;> [exact Or.inr ⟨h6.symm,
          rfl⟩; exact Or.inl mem_cons_self])
        (Or.inl ∘ aD _)⟩
    · rw [if_neg hq]
      obtain ⟨⟨r1, r2⟩, r3, ⟨cw, hcw, w1, w2⟩, r5⟩ := ih ⟨fun y m => ha y (aD _ m), p2⟩
      exact ⟨⟨fun c h => (aE.mp h).elim (· ▸ ⟨hW', he'⟩) (r1 c),
       cS.mpr ⟨fun c h => (r5 c h).elim (p1 c) fun ⟨q, _⟩ =>
        q ▸ fun k => hq ((wEi hW hW').mpr k.symm), r2⟩⟩,
       fun c h => (aE.mp h).elim (· ▸ ⟨_, aC, rfl, le_rfl⟩) fun m =>
        let ⟨c', k, u, v⟩ := r3 c m; ⟨c', aD _ k, u, v⟩,
       ⟨cw, aD _ hcw, w1, w2⟩,
       fun c h => (aE.mp h).elim (· ▸ Or.inl aC) (fun h => (r5 c h).imp_left (aD _))⟩
 have hmg : ∀ (ys : List β) (a : List IC), (∀ y ∈ ys, y ∈ xs) → P a →
  (∀ c ∈ a, ∃ x ∈ xs, wpLang c.1 = wpLang (toW x) ∧ c.2 = toE x) →
  let r := (ys.map fun x => (toW x, toE x)).foldl (fun b z => insertIdealClass z.1 z.2 b) a
  P r ∧ (∀ c ∈ r, ∃ x ∈ xs, wpLang c.1 = wpLang (toW x) ∧ c.2 = toE x) ∧
  (∀ y ∈ ys, ∃ c ∈ r, wpLang c.1 = wpLang (toW y) ∧ evalExpPoly (toE y) ≤ evalExpPoly c.2) ∧
  ∀ c ∈ a, ∃ c' ∈ r, wpLang c'.1 = wpLang c.1 ∧ evalExpPoly c.2 ≤ evalExpPoly c'.2 := fun ys => by
  induction ys with
  | nil => exact fun _ _ h1 h2 => ⟨h1, h2, by simp, fun c h => ⟨c, h, rfl, le_rfl⟩⟩
  | cons y ys iy =>
    intro a hy h1 h2; have yx := hy y aC
    obtain ⟨a1, a3, ⟨cy, cY, y1, y2⟩, a5⟩ := h3 _ _ a (hsp y yx).1 (hsp y yx).2.1 h1
    obtain ⟨r1, r3, r4, r5⟩ := iy _ (hy · ∘ aD _) a1
     fun c h => (a5 c h).elim (h2 c) fun ⟨w, e⟩ => ⟨y, yx, w, e⟩
    exact ⟨r1, r3, fun z h => (aE.mp h).elim
     (fun e => by
       subst e; obtain ⟨c', k, u, v⟩ := r5 cy cY; exact ⟨c', k, u.trans y1, y2.trans v⟩) (r4 z),
     fun c h => let ⟨c1, k1, g1, g2⟩ := a3 c h; let ⟨c2, k2, f1, f2⟩ := r5 c1 k1
      ⟨c2, k2, f1.trans g1, g2.trans f2⟩⟩
 let cs := mergeIdealClasses (xs.map fun x => (toW x, toE x))
 obtain ⟨⟨h0, pW⟩, hwit, hE, _⟩ := hmg xs [] (fun _ h => h) ⟨by simp, .nil⟩ (by simp)
 let fxs (c : IC) := xs.filter fun x => wpEquiv (toW x) c.1
 let fam (c : IC) := ⋃ x ∈ fxs c, toL x
 obtain ⟨nF, _, eV⟩ := pCS cs.length cs le_rfl h0 pW fam fun c hc => by
  obtain ⟨x0, h7, x0W, x0E⟩ := hwit c hc; obtain ⟨h0W, _, _, h5, zO⟩ := hsp x0 h7
  have h8 := sX (fxs c) toL fun y h => (hsp y (aA.mp h).1).2.2.1
  have cK : downClosure (fam c) ⊆ wpLang c.1 := fun u ⟨v, hv, s⟩ => by
   obtain ⟨y, yf, vy⟩ := bZ.mp hv; obtain ⟨yx, hq⟩ := aA.mp yf
   exact ((wEi (hsp y yx).1 (h0 c hc).1).mp hq) ▸ (hsp y yx).2.2.2.1 ▸ ⟨v, vy, s⟩
  refine ⟨h8, cK, gZ h8 fun u hu => ?_,
   toL x0, fun _ h => dY (aA.mpr ⟨h7, (wEi h0W (h0 c hc).1).mpr x0W.symm⟩) h,
   h5.trans x0W.symm, x0E ▸ zO⟩
  rw [show oY (fam c) u = ⋃ y ∈ fxs c, oY (toL y) u by
   exact cZ fun z => by
     simp only [notAbove, fam, mem_iUnion, mem_ofPred]; exact ⟨fun ⟨⟨y, h, m⟩, n⟩ =>
      ⟨y, h, m, n⟩, fun ⟨y, h, m, n⟩ => ⟨⟨y, h, m⟩, n⟩⟩]
  refine yT (fxs c) _ (fun y h => qD (fun _ h => h.1) (hsp y (aA.mp h).1).2.2.1) fun y h => ?_
  obtain ⟨yx, hq⟩ := aA.mp h; obtain ⟨yW, _, yB, ydc, yo⟩ := hsp y yx
  have wY := (wEi yW (h0 c hc).1).mp hq
  obtain ⟨uy, uY, uU⟩ : u ∈ downClosure (toL y) := ydc.symm ▸ wY.symm ▸ cK ⟨u, hu, .refl u⟩
  obtain ⟨c', hc', c'W, c'le⟩ := hE y yx; have cC : c' = c := dX fun ne => by
   have hp : ∀ {xs : List IC}, xs.Pairwise (fun a b => wpLang a.1 ≠ wpLang b.1) →
    ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → wpLang a.1 ≠ wpLang b.1 := by
    intro xs h; induction h with
    | nil => intro _ m; cases m
    | @cons x0 tl hr _ ih =>
      intro a ha b hb nE
      rcases aE.mp ha with rfl | ha
      · exact (aE.mp hb).elim (fun e => (nE e.symm).elim) (hr b)
      · exact (aE.mp hb).elim (fun e => e ▸ (hr a ha).symm) fun hb => ih a ha b hb nE
   exact hp pW c' hc' c hc ne (c'W.trans wY)
  subst cC
  exact (gA (L1 := oY (toL y) u) (L2 :=
    oY (toL y) uy) (fun _ h => ⟨h.1, fun s => h.2 (uU.trans s)⟩) (qD (fun _ h => h.1) yB)).trans_lt
   ((yo ▸ nJ yB uY).trans_le ((jS aX).mpr c'le))
 exact ⟨nF, (show (⋃ x ∈ xs, toL x) = ⋃ c ∈ cs, fam c from cZ fun w =>
  ⟨fun h => let ⟨x, hx, hw⟩ := bZ.mp h; let ⟨c, hc, cW, _⟩ := hE x hx
   dY hc (dY (aA.mpr ⟨hx, (wEi (hsp x hx).1 (h0 c hc).1).mpr cW.symm⟩) hw),
   fun h => let ⟨_, _, h⟩ := bZ.mp h; let ⟨x, hf, hw⟩ := bZ.mp h
    dY (aA.mp hf).1 hw⟩) ▸ eV⟩
private abbrev sMP := @subwordOrdinal_merge_peel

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
        ⋃ P ∈ condenseFrom n q trG acc fuel rem p, chainLang trG P)
  | 0, rm, _, hl, _, p, hp => (not_mem_nil (eq_nil_of_length_eq_zero (Nat.le_zero.mp hl) ▸ hp)).elim
  | fuel + 1, rm, hnd, hfl, hq, p, hp => by
    let K := sccIn q trG rm p; let nt := !(sccAlpha n trG K).isEmpty
    let ex := if nt then K else [p]; let rm' := rm.filter (!natMem · K)
    have hpK : p ∈ K := (eK hnd hq).mpr ⟨hp, ⟨[], .nil hp⟩, ⟨[], .nil hp⟩⟩
    have hKs := (wB (trans := trG) hnd hq p).1; have hnd' : rm'.Nodup := hnd.filter _
    have hl' : rm'.length < rm.length := vU hp (by simp [eH.mpr hpK])
    have hq' : rm'.length ≤ q := by omega
    have hm' {x} (hx : x ∈ rm) (hn : x ∉ K) : x ∈ rm' :=
     mem_filter.mpr ⟨hx, by simp [Bool.eq_false_iff.mpr (mt eH.mp hn)]⟩
    have hsub (s : ℕ) (hs : s ∈ rm') : sccIn q trG rm' s = sccIn q trG rm s := by
     have ⟨sR, sK⟩ := aA.mp hs; have sN : s ∉ K := fun h => by simp [eH.mpr h] at sK
     have nO : ∀ {x y w}, RunIn trG rm x w y → y ∈ sccIn q trG rm s →
      (∃ wx, RunIn trG rm s wx x) → RunIn trG rm' x w y := by
      intro _ _ _ hr; induction hr with
      | nil hx => exact fun hy ⟨wx, h3⟩ => .nil (hm' hx fun hK => sN ((eK hnd hq).mpr
         ⟨sR, ⟨_, ((eK hnd hq).mp hK).2.1.choose_spec.append ((eK hnd hq).mp hy).2.2.choose_spec⟩,
          ⟨_, h3.append ((eK hnd hq).mp hK).2.2.choose_spec⟩⟩))
      | cons hx he hr' ihr =>
        intro hy ⟨wx, h3⟩
        refine .cons (hm' hx fun hK =>
          sN ((eK hnd hq).mpr ⟨sR, ?_, ⟨_, h3.append ((eK hnd hq).mp hK).2.2.choose_spec⟩⟩)) he
         (ihr hy ⟨_, h3.append (.cons hx he (.nil hr'.start_mem))⟩)
        exact ⟨_,
          ((eK hnd hq).mp hK).2.1.choose_spec.append ((RunIn.cons hx he hr').append ((eK hnd hq).mp
           hy).2.2.choose_spec)⟩
     have r0 : s ∈ sccIn q trG rm s := (eK hnd hq).mpr ⟨sR, ⟨[], .nil sR⟩, ⟨[], .nil sR⟩⟩
     have iF (u : ℕ) : u ∈ sccIn q trG rm' s ↔ u ∈ sccIn q trG rm s := by
      rw [eK hnd' hq', eK hnd hq]
      exact ⟨fun ⟨hu, ⟨_, h1⟩, _, h2⟩ => ⟨(aA.mp hu).1,
       ⟨_, h1.mono (fun _ => id) fun _ h => (aA.mp h).1⟩,
       ⟨_, h2.mono (fun _ => id) fun _ h => (aA.mp h).1⟩⟩,
       fun hu => let h1 := nO hu.2.1.choose_spec ((eK hnd hq).mpr hu) ⟨[], .nil sR⟩
        ⟨h1.end_mem, ⟨_, h1⟩, ⟨_, nO hu.2.2.choose_spec r0 hu.2.1⟩⟩⟩
     simp only [sccIn, rm', filter_filter]; exact filter_congr fun u hu => lM.mpr (by
      have hf := iF u; simp only [sccIn, rm', aA, hu, true_and, aY, and_comm] at hf ⊢; exact hf)
    have hD (p' : ℕ) (hp' : p' ∈ ex) : let hd : Chain := if nt then [inr (K, p, p')] else []
     (chainValid n q trG hd ∧ ∀ K0 s s', inr (K0, s, s') ∈ hd → K0 = sccIn q trG rm s ∧ s ∈ rm) ∧
     chainLang trG hd = sccLang trG K p p' := by
     cases h0 : nt
     · have he : sccAlpha n trG K = [] := isEmpty_iff.mp (by simpa [nt] using h0)
       obtain rfl : p' = p := by simpa [ex, h0] using hp'
       exact ⟨⟨by simp [chainValid], by simp⟩, ext fun w => ⟨fun h =>
         (mem_singleton_iff.mp h) ▸ .nil hpK,
        fun hr => by cases w with
          | nil => rfl
          | cons a _ => cases he ▸ hr.labels_mem_sccAlpha htn a aC⟩⟩
     · have nE : sccAlpha n trG K ≠ [] := fun h => by simp [nt, h] at h0
       exact ⟨⟨fun _ h => mem_singleton.mp h ▸ ⟨hKs, (jU _ rm).trans hq, nZ.mpr nE,
        hpK, by simpa [ex, h0] using hp'⟩,
        fun _ _ _ h => by
          rcases (by simpa using h : _ ∧ _ ∧ _) with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, hp⟩⟩,
        by ext; simp [chainLang, langConcat, langAppend, atomLang]⟩
    have hex (p' : ℕ) (h : p' ∈ K) : p' ∈ ex := by
     cases h0 : nt
     · obtain ⟨_, hw⟩ := hKs.2 p hpK p' h; cases hw with
       | nil => simp [ex, h0]
       | cons a e b => cases (isEmpty_iff.mp (by simpa [nt] using h0) : sccAlpha n trG K = []) ▸
          (RunIn.cons a e b).labels_mem_sccAlpha htn _ aC
     · simp [ex, h0, h]
    have ih (x : ℕ) (hx : x ∈ rm') :=
      condenseFrom_spec n q trG acc htn fuel rm' hnd' (by omega) hq' x hx
    refine ⟨fun P hP => ?_, Subset.antisymm ?_ ?_⟩
    · rcases aP.mp hP with hP | hP
      · obtain ⟨p', hf, rfl⟩ := aF.mp hP; exact (hD p' (aA.mp hf).1).1
      · obtain ⟨p', hp', hP⟩ := aQ.mp hP; obtain ⟨e, eF, hP⟩ := aQ.mp hP
        obtain ⟨tl, tL, rfl⟩ := aF.mp hP; obtain ⟨eG, eC⟩ := aA.mp eF; rw [aY, bF, eH] at eC
        obtain ⟨hv, hs⟩ := (ih e.2.2 eC.2).1 tl tL; obtain ⟨v0, hs0⟩ := (hD p' hp').1
        refine ⟨fun A hA => ?_, fun K0 s s' m => ?_⟩
        · simp only [aJ, aP, bC] at hA; exact hA.elim (v0 A) (·.elim (· ▸ htn e eG) (hv A))
        · simp only [aJ, aP, bC, reduceCtorEq, false_or] at m
          exact m.elim (hs0 K0 s s') fun h => ⟨(hs K0 s s' h).1.trans (hsub s (hs K0 s s' h).2),
           (aA.mp (hs K0 s s' h).2).1⟩
    · rintro w ⟨r, rA, _, hU⟩
      have sT : ∀ {x y v}, RunIn trG rm x v y → (∃ wx,
        RunIn trG rm p wx x) → x ∉ K → RunIn trG rm' x v y := by
       intro _ _ _ h; induction h with
       | nil hx => exact fun _ hn => .nil (hm' hx hn)
       | cons hx he h' ir =>
         intro ⟨wx, h3⟩ hn
         exact RunIn.cons (hm' hx hn) he (ir ⟨_,
           h3.append (.cons hx he (.nil h'.start_mem))⟩ fun h1 =>
          hn ((eK hnd hq).mpr ⟨hx, ⟨wx, h3⟩, ⟨_, .cons hx he ((eK hnd hq).mp h1).2.2.choose_spec⟩⟩))
      have sP : ∀ {s t u}, RunIn trG rm s u t → s ∈ K → (t ∈ K ∧ RunIn trG K s u t) ∨
       ∃ e ∈ trG, e.1 ∈ K ∧ e.2.2 ∈ rm' ∧ ∃ u1 u2, u = u1 ++ e.2.1 :: u2 ∧
        RunIn trG K s u1 e.1 ∧ RunIn trG rm' e.2.2 u2 t := by
       clear hU rA; intro _ _ _ h; induction h with
       | nil => exact fun hs => Or.inl ⟨hs, .nil hs⟩
       | @cons s0 a s1 _ us sR he h' ir =>
         intro hs; by_cases h1 : s1 ∈ K
         · exact (ir h1).imp (fun ⟨a, b⟩ => ⟨a, .cons hs he b⟩)
            fun ⟨e, g, k, m, u1, u2, eu, a1, a2⟩ =>
              ⟨e, g, k, m, a :: u1, u2, eu ▸ rfl, .cons hs he a1, a2⟩
         · obtain ⟨_, hws⟩ := hKs.2 p hpK s0 hs
           have hr' := sT h' ⟨_, (hws.mono (fun _ => id) fun _ => mZ).append
            (.cons sR he (.nil h'.start_mem))⟩ h1
           exact Or.inr ⟨(s0, a, s1), he, hs, hr'.start_mem, [], us, rfl, .nil hs, hr'⟩
      rcases sP hU hpK with ⟨rK, hKr⟩ | ⟨e, eG, h7, h5, u1, u2, rfl, h1, h2⟩
      · exact bZ.mpr ⟨_, jG _ (aF.mpr
         ⟨r, aA.mpr ⟨hex r rK, eH.mpr rA⟩, rfl⟩), (hD r (hex r rK)).2.symm ▸ hKr⟩
      · have h6 : u2 ∈ ⋃ P ∈ condenseFrom n q trG acc fuel rm' e.2.2, chainLang trG P :=
         (ih e.2.2 h5).2 ▸ ⟨r, rA, h2.end_mem, h2⟩
        obtain ⟨tl, tL, hu2⟩ := bZ.mp h6
        refine bZ.mpr ⟨_, iV _ (aQ.mpr ⟨e.1, hex e.1 h7, aQ.mpr
         ⟨e, aA.mpr ⟨eG, aY _ _ |>.mpr ⟨beq_refl _, eH.mpr h5⟩⟩, aF.mpr ⟨tl, tL, rfl⟩⟩⟩), ?_⟩
        rw [aJ, kN, kN, (hD e.1 (hex e.1 h7)).2]
        exact ⟨u1, h1, _, ⟨[e.2.1], by
          simp [chainLang, langConcat, langAppend, atomLang], u2, hu2, rfl⟩, rfl⟩
    · intro w hw; obtain ⟨P, hP, h4⟩ := bZ.mp hw; rcases aP.mp hP with hP | hP
      · obtain ⟨p', hf, rfl⟩ := aF.mp hP; obtain ⟨he, ha⟩ := aA.mp hf; rw [(hD p' he).2] at h4
        exact ⟨p', eH.mp ha, mZ h4.end_mem, h4.mono (fun _ => id) fun _ => mZ⟩
      · obtain ⟨p', hp', hP⟩ := aQ.mp hP; obtain ⟨⟨e1, ea, e2⟩, eF, hP⟩ := aQ.mp hP
        obtain ⟨tl, tL, rfl⟩ := aF.mp hP; obtain ⟨eG, eC⟩ := aA.mp eF
        rw [aY, bF, eH] at eC; obtain ⟨rfl, h5⟩ := eC; rw [aJ, kN, kN, (hD e1 hp').2] at h4
        obtain ⟨u1, h1, _, ⟨ua, hua, u2, h2, rfl⟩, rfl⟩ := h4
        obtain rfl : ua = [ea] := by simpa [chainLang, langConcat, langAppend, atomLang] using hua
        obtain ⟨r, rA, hrr, r2⟩ : u2 ∈ _ := (ih e2 h5).2.symm ▸ bZ.mpr ⟨tl, tL, h2⟩
        have r1 := h1.mono (fun _ => id) fun _ => mZ
        exact ⟨r, rA, (aA.mp hrr).1,
         r1.append (.cons r1.end_mem eG (r2.mono (fun _ => id) fun _ h => (aA.mp h).1))⟩
private abbrev cFS := @condenseFrom_spec
private theorem yF (M : NC) :
    let cd := condenseNFA M
    (∀ e ∈ cd.1, e.2.1 < M.1) ∧
    (∃ gd : List ℕ, gd.Pairwise (· < ·) ∧ gd.Nodup ∧ gd.length ≤ M.2.1 ∧ (∀ v ∈ gd, v < M.2.1) ∧
      (∀ e ∈ cd.1, e.1 ∈ gd ∧ e.2.2 ∈ gd) ∧
      ∀ P ∈ cd.2, chainValid M.1 M.2.1 cd.1 P ∧
        ∀ K s s', inr (K, s, s') ∈ P → K = sccIn M.2.1 cd.1 gd s ∧ s ∈ gd) ∧
    nfaLang M = ⋃ P ∈ cd.2, chainLang cd.1 P := by
 rcases M with ⟨n, q, tr, init, h8⟩
 let tr0 := tr.filter fun e => Nat.blt e.1 q && Nat.blt e.2.1 n && Nat.blt e.2.2 q
 let Q := range q
 let gd := Q.filter fun v =>
  (init.any fun s => Nat.blt s q && natMem v (reachIn q tr0 Q s)) &&
  (h8.any fun r => Nat.blt r q && natMem r (reachIn q tr0 Q v))
 let trG := tr0.filter fun e => natMem e.1 gd && natMem e.2.2 gd
 let acG := h8.filter (natMem · gd)
 have tN (e) (he : e ∈ trG) : e.2.1 < n := by
  have h := (aA.mp (aA.mp he).1).2; simp only [aY, aW] at h; exact h.1.2
 have nD : gd.Nodup := dQ.filter _; have h5 : gd.length ≤ q := (jU _ Q).trans_eq lG
 have csp (s) (hs : s ∈ gd) := cFS n q trG acG tN q gd nD h5 h5 s hs
 refine ⟨tN, ⟨gd, lY.filter _, nD, h5, fun _ h => aM.mp (aA.mp h).1,
  fun e he => by
   have h := (aA.mp he).2; rw [aY, eH, eH] at h; exact h,
  fun P hP => by
   obtain ⟨s, hs, h6⟩ := aQ.mp hP; exact (csp s (eH.mp (aA.mp hs).2)).1 P h6⟩,
  cZ fun w => ⟨fun ⟨s, sI, r, rA, h0⟩ => ?_, fun hw => ?_⟩⟩
 · have h3 {v u1 u2} (h1 : RunIn tr0 Q s u1 v) (h2 : RunIn tr0 Q v u2 r) : v ∈ gd :=
    aA.mpr ⟨h1.end_mem, (aY _ _).mpr
     ⟨any_eq_true.mpr ⟨s, sI, (aY _ _).mpr ⟨aW.mpr (aM.mp h0.start_mem),
      eH.mpr ((uD dQ lG.le).mpr ⟨_, h1⟩)⟩⟩,
      any_eq_true.mpr ⟨r, rA, (aY _ _).mpr ⟨aW.mpr (aM.mp h0.end_mem),
       eH.mpr ((uD dQ lG.le).mpr ⟨_, h2⟩)⟩⟩⟩⟩
   have hrg : ∀ u {v u1}, RunIn tr0 Q s u1 v → RunIn tr0 Q v u r → RunIn trG gd v u r := fun u => by
    induction u with
    | nil => intro v u1 h1 h2; cases h2 with | nil hv => exact .nil (h3 h1 (.nil hv))
    | cons a ws ih =>
      intro v u1 h1 h2; cases h2 with | cons hp he tL =>
       have h1' := h1.append (.cons hp he (.nil tL.start_mem))
       exact .cons (h3 h1 (.cons hp he tL)) (aA.mpr ⟨he, (aY _ _).mpr
        ⟨eH.mpr (h3 h1 (.cons hp he tL)), eH.mpr (h3 h1' tL)⟩⟩) (ih h1' tL)
   have h4 := h3 (.nil h0.start_mem) h0
   have hm : w ∈ ⋃ P ∈ condenseFrom n q trG acG q gd s, chainLang trG P := (csp s h4).2 ▸
    ⟨r, aA.mpr ⟨rA, eH.mpr (h3 h0 (.nil h0.end_mem))⟩,
     h3 h0 (.nil h0.end_mem), hrg _ (.nil h0.start_mem) h0⟩
   obtain ⟨P, hP, h7⟩ := bZ.mp hm; exact bZ.mpr ⟨P, aQ.mpr ⟨s, aA.mpr ⟨sI, eH.mpr h4⟩, hP⟩, h7⟩
 · obtain ⟨P, hP, h7⟩ := bZ.mp hw; obtain ⟨s, hs, h6⟩ := aQ.mp hP; obtain ⟨sI, h4⟩ := aA.mp hs
   obtain ⟨r, rA, _, hU⟩ : w ∈ { u | ∃ r ∈ acG, r ∈ gd ∧ RunIn trG gd s u r } :=
    (csp s (eH.mp h4)).2.symm ▸ bZ.mpr ⟨P, h6, h7⟩
   exact ⟨s, sI, r, (aA.mp rA).1, hU.mono (fun _ h => (aA.mp h).1) fun _ h => (aA.mp h).1⟩

/-- Theorem 4 (NFA Evaluation): `computeNFAOrdinal M` is normal and equals `o(nfaLang M)`. -/
theorem subwordOrdinal_nfaLang_eq (M : FinNFACode) :
    ordCNFNormal (computeNFAOrdinal M) ∧
    subwordOrdinal (nfaLang M) = evalOrdCNF (computeNFAOrdinal M) := by
 obtain ⟨tN, ⟨gd, hgp, nD, hgq, gL, heg, cV⟩, h0⟩ := yF M
 rcases M with ⟨n, q, tr, init, acc⟩; let cd := condenseNFA (n, q, tr, init, acc)
 let row := ((sccRankTable n q cd.1 (range q))[2 ^ n - 1]?).getD []
 let rk : CA → ℕ | inl _ => 0 | inr (_, p, _) => (row[p]?).getD 0
 have hmt : maskTrans cd.1 (2 ^ n - 1) = cd.1 := lJ.mpr fun e he => by
  simpa [testBit_two_pow_sub_one] using tN e he
 have sC (s : ℕ) (hs : s ∈ gd) : sccIn q cd.1 (range q) s = sccIn q cd.1 gd s := by
  have iF (u : ℕ) : u ∈ sccIn q cd.1 (range q) s ↔ u ∈ sccIn q cd.1 gd s := by
   rw [eK dQ lG.le, eK nD hgq]
   have h3 : ∀ {x y w}, x ∈ gd → RunIn cd.1 (range q) x w y → RunIn cd.1 gd x w y := fun hx hr => by
    induction hr with | nil => exact .nil hx | cons _ e h' ih => exact .cons hx e (ih (heg _ e).2)
   exact ⟨fun ⟨_, ⟨_, h1⟩, _, h2⟩ =>
     ⟨(h3 hs h1).end_mem, ⟨_, h3 hs h1⟩, ⟨_, h3 (h3 hs h1).end_mem h2⟩⟩,
    fun ⟨hu, ⟨_, h1⟩, _, h2⟩ => ⟨aM.mpr (gL u hu),
     ⟨_, h1.mono (fun _ => id) fun x h => aM.mpr (gL x h)⟩,
     ⟨_, h2.mono (fun _ => id) fun x h => aM.mpr (gL x h)⟩⟩⟩
  exact ((perm_ext_iff_of_nodup (dQ.filter _) (nD.filter _)).mpr iF).eq_of_pairwise'
   (lY.filter _) (hgp.filter _)
 have rK (P : Chain) (hP : P ∈ cd.2) : chainGreedyExpWith n (atomAlpha n cd.1) rk P =
  chainGreedyExp n q cd.1 P := by
  suffices h : ∀ A ∈ P, rk A = atomRank n q cd.1 A by
   have hg (ks : List ℕ) : ks.foldl (rF (atomAlpha n cd.1) rk P) [] =
    ks.foldl (rF (atomAlpha n cd.1) (atomRank n q cd.1) P) [] := by
    have hci i j : chainIndepAt (atomAlpha n cd.1) rk P i j = chainIndepAt (atomAlpha n cd.1)
      (atomRank n q cd.1) P i j := by
     simp only [chainIndepAt]
     cases h1 : P[min i j]? <;> cases h2 : P[max i j]? <;> dsimp only
     rw [h _ (gmm h1), h _ (gmm h2)]
    have hp ac r : rF (atomAlpha n cd.1) rk P ac r = rF (atomAlpha n cd.1) (atomRank n q cd.1) P ac
      r :=
     aH (foldl · ac (range P.length)) (funext fun a => funext fun i => by
      cases hi : P[i]?
      · rfl
      · dsimp only; simp only [h _ (mem_of_getElem? hi), hci])
    have : ∀ a,
      ks.foldl (greedyRankPass (atomAlpha n cd.1) rk P) a = ks.foldl (greedyRankPass (atomAlpha n
       cd.1) (atomRank n q cd.1) P) a := by
      induction ks with
      | nil => exact fun _ => rfl
      | cons r ks ik => exact fun a => by simp only [bU, hp a r]; exact ik _
    exact this []
   simp only [chainGreedyExpWith, chainGreedyExp, chainGreedyFrom, hg]
   generalize foldl _ [] _ = J; dsimp only [indexSetExp]; generalize ([] : ExpPoly) = a
   induction J generalizing a with
   | nil => rfl
   | cons i J iJ => simp only [bU]; rw [iJ]; congr 1; cases hi : P[i]? with
     | none => rfl | some A => simp only [h A (gmm hi)]
  rintro (_ | ⟨K, s, s'⟩) hA; · rfl
  obtain ⟨rfl, hs⟩ := (cV P hP).2 K s s' hA
  have ht := (sccRankTable_eq n q cd.1 (range q) dQ lG.le fun _ => aM.mp).2
   (2 ^ n - 1) (Nat.sub_lt (tpp n) Nat.zero_lt_one) s (gL s hs)
  simpa [rk, row, atomRank, hmt, sC s hs] using ht
 have h4 := sMP cd.2 (chainToWP n cd.1)
  (chainGreedyExpWith n (atomAlpha n cd.1) rk) (chainLang cd.1) fun P h5 => by
   obtain ⟨hv, _⟩ := cV P h5; rw [rK P h5]
   exact ⟨(dCL tN hv).2, nY .., gM tN hv, (dCL tN hv).1, (sCL n q tN hv).2.2⟩
 exact ⟨h4.1, (aH subwordOrdinal h0).trans h4.2⟩

private abbrev sNF := @subwordOrdinal_nfaLang_eq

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

theorem nfaLang_dfaToNFA (D : FinDFACode) : nfaLang (dfaToNFA D) = dfaLanguage D := by
 rcases D with ⟨n, q, tr, s0, acc⟩
 let st (s a : ℕ) := match tr.lookup (s, a) with | some t => if t < q then t else s | none => s
 have sL {s a} (h : s < q) : st s a < q := by
  change (match tr.lookup (s, a) with | some t => if t < q then t else s | none => s) < q
  cases tr.lookup (s, a) with
    | none => exact h
    | some t => dsimp only; split_ifs with g; · exact g
                exact h
 let es : TL := (range q).flatMap fun s => (range n).map fun a => (s, a, st s a)
 have hU : ∀ w {s r}, s < q → (∀ a ∈ w, a < n) → (RunIn es (range q) s w r ↔ w.foldl st s = r) :=
   fun w => by
  induction w with
  | nil => exact fun hs _ => ⟨fun h => by cases h; rfl, fun h => h ▸ .nil (aM.mpr hs)⟩
  | cons a ws ih => exact fun hs hw =>
     ⟨fun h => by cases h with | cons _ he hr =>
      simp only [es, aQ, aM, aF] at he
      rcases he with ⟨s1, _, a1, _, eQ⟩; rcases Prod.mk.inj eQ with ⟨rfl,
        e2⟩; rcases Prod.mk.inj e2 with ⟨rfl, rfl⟩
      exact (ih (sL hs) fun b m => hw b (aD _ m)).mp hr,
      fun hf => .cons (aM.mpr hs) (aQ.mpr ⟨_, aM.mpr hs, aF.mpr ⟨a, aM.mpr (hw a aC), rfl⟩⟩)
       ((ih (sL hs) fun b m => hw b (aD _ m)).mpr hf)⟩
 have fL (w : List ℕ) : ∀ {s}, s < q → w.foldl st s < q := by
  induction w with | nil => exact id | cons _ _ ih => exact fun h => ih (sL h)
 have eS : ((range q).flatMap fun s => (range n).map fun a => (s, a, match tr.lookup (s, a) with
  | some t => if t.blt q = true then t else s | none => s)) = es :=
  lZ fun s _ => jV fun a _ => Prod.ext rfl (Prod.ext rfl (by
   dsimp only [st]; cases tr.lookup (s, a) with
     | none => rfl
     | some t => dsimp only; simp [blt_eq]))
 have fE : es.filter (fun e => e.1.blt q && e.2.1.blt n && e.2.2.blt q) = es :=
  lJ.mpr fun e he => by
   obtain ⟨s, hs, hm⟩ := aQ.mp he; obtain ⟨a, ha, rfl⟩ := aF.mp hm
   simp [blt_eq, List.mem_range.mp hs, List.mem_range.mp ha, sL (List.mem_range.mp hs)]
 ext w; change (∃ s ∈ [s0], ∃ r ∈ filter (fun s => s.blt q) acc, RunIn (filter (fun e =>
   e.1.blt q && e.2.1.blt n && e.2.2.blt q) _) (List.range q) s w r) ↔ _
 rw [eS, fE]; dsimp only [dfaLanguage]
 refine ⟨fun ⟨s, sM, r, rM, hr⟩ => ?_, fun ⟨h0, wN, hac⟩ => ⟨s0, mem_singleton_self _, _,
  aA.mpr ⟨hac, aW.mpr (fL w h0)⟩, (hU w h0 wN).mpr rfl⟩⟩
 obtain rfl := mem_singleton.mp sM; have h0 := aM.mp hr.start_mem; have wN : ∀ a ∈ w, a < n := by
  have : ∀ {s t u}, RunIn es (List.range q) s u t → ∀ a ∈ u, a < n := by
    intro _ _ _ h; induction h with
    | nil => simp
    | cons _ he _ ir =>
      rintro b hb; rcases aE.mp hb with rfl | hb
      · obtain ⟨_, _, hm⟩ := aQ.mp he; obtain ⟨_, ha, ⟨⟩⟩ := aF.mp hm; exact aM.mp ha
      · exact ir b hb
  exact this hr
 exact ⟨h0, wN, (hU w h0 wN).mp hr ▸ (aA.mp rM).1⟩
private abbrev nD2 := @nfaLang_dfaToNFA

def computeDFAOrdinal (D : FinDFACode) : OrdCNF := computeNFAOrdinal (dfaToNFA D)
private abbrev rH := computeDFAOrdinal

theorem subwordOrdinal_dfaLanguage_eq (D : FinDFACode) :
    ordCNFNormal (computeDFAOrdinal D) ∧
    subwordOrdinal (dfaLanguage D) = evalOrdCNF (computeDFAOrdinal D) := by
 rw [← nD2]; exact sNF (dfaToNFA D)
private abbrev sDF := @subwordOrdinal_dfaLanguage_eq

/-! ## Section 6. Primitive Recursiveness, Computability, and Standard Representations -/
private theorem p1 {α β : Type} [Primcodable α] [Primcodable β] : Primrec (@Prod.fst α β) :=
  Primrec.fst
private theorem p2 {α β : Type} [Primcodable α] [Primcodable β] : Primrec (@Prod.snd α β) :=
  Primrec.snd
private theorem q11 {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] :
    Primrec (fun x : (α × β) × γ => x.1.1) := p1.comp p1
private theorem q12 {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] :
    Primrec (fun x : α × β × γ => x.2.1) := p1.comp p2
private theorem q21 {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] :
    Primrec (fun x : (α × β) × γ => x.1.2) := p2.comp p1
private theorem q22 {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] :
    Primrec (fun x : α × β × γ => x.2.2) := p2.comp p2
private abbrev cA {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    {f : A → B × C} (h : Primrec f) := p1.comp h
private abbrev cB {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    {f : A → B × C} (h : Primrec f) := p2.comp h
private abbrev cC {A B C D : Type} [Primcodable A] [Primcodable B] [Primcodable C] [Primcodable D]
    {f : A → (B × C) × D} (h : Primrec f) := q11.comp h
private abbrev cD {A B C D : Type} [Primcodable A] [Primcodable B] [Primcodable C] [Primcodable D]
    {f : A → B × C × D} (h : Primrec f) := q12.comp h
private abbrev cE {A B C D : Type} [Primcodable A] [Primcodable B] [Primcodable C] [Primcodable D]
    {f : A → (B × C) × D} (h : Primrec f) := q21.comp h
private abbrev cF {A B C D : Type} [Primcodable A] [Primcodable B] [Primcodable C] [Primcodable D]
    {f : A → B × C × D} (h : Primrec f) := q22.comp h
private theorem pc {α β : Type} [Primcodable α] [Primcodable β] (x : β) :
    Primrec (fun _ : α => x) := Primrec.const x
private theorem pp {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → β} {g : α → γ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => (f a, g a) :=
  Primrec.pair hf hg
private theorem pcd {α β : Type} [Primcodable α] [Primcodable β]
    {c : α → Bool} {f g : α → β} (hc : Primrec c) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => bif c a then f a else g a := Primrec.cond hc hf hg
private theorem pBeq : Primrec₂ Nat.beq :=
  Primrec.of_eq (Primrec.beq : Primrec fun p : ℕ × ℕ => p.1 == p.2) fun ⟨a, b⟩ => by
    cases h : a.beq b
    · exact beq_eq_false_iff_ne.mpr fun (e : a = b) => by rw [e, Nat.beq_refl] at h; cases h
    · exact beq_iff_eq.mpr (Nat.beq_eq.mp h)
private theorem pBle : Primrec₂ Nat.ble :=
  (pBeq.comp Primrec.nat_sub (pc 0)).of_eq fun ⟨a, b⟩ => by
    cases h : a.ble b
    · exact Bool.eq_false_iff.mpr fun e => by
        rw [Nat.ble_eq.mpr (Nat.le_of_sub_eq_zero (Nat.beq_eq.mp e))] at h; cases h
    · exact Nat.beq_eq.mpr (Nat.sub_eq_zero_of_le (Nat.ble_eq.mp h))
private theorem pBlt : Primrec₂ Nat.blt := pBle.comp (Primrec.succ.comp p1) p2
private theorem pAnd : Primrec₂ Bool.and :=
  (pcd p1 p2 (pc false)).of_eq fun ⟨a, _⟩ => by cases a <;> rfl
private theorem pOr : Primrec₂ Bool.or :=
  (pcd p1 (pc true) p2).of_eq fun ⟨a, _⟩ => by cases a <;> rfl
private theorem eD6 : Pr Bool.not :=
  (pcd .id (pc false) (pc true)).of_eq fun b => by cases b <;> rfl
private theorem pOpt {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → Option β} {g : α → γ} {h : α × β → γ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => Option.casesOn (motive := fun _ => γ) (f a) (g a) fun b => h (a, b) :=
  Primrec.option_casesOn hf hg (show Primrec₂ fun a b => h (a, b) from hh)
private theorem eE4 {A B G δ : Type} [Primcodable A] [Primcodable B] [Primcodable G]
    [Primcodable δ] {f : A → B ⊕ G} {g : A × B → δ} {h : A × G → δ}
    (hf : Pr f) (hg : Pr g) (hh : Pr h) :
    Pr fun a => Sum.casesOn (motive := fun _ => δ) (f a)
      (fun b => g (a, b)) fun c => h (a, c) := by
 have hd := Primrec.nat_div2.comp (Primrec.encode.comp hf)
 exact Primrec.option_some_iff.mp ((pcd (Primrec.nat_bodd.comp (Primrec.encode.comp hf))
  (pOpt ((@Primrec.decode G _).comp hd) (pc none) (Primrec.option_some.comp hh))
  (pOpt ((@Primrec.decode B _).comp hd) (pc none) (Primrec.option_some.comp hg))).of_eq
  fun a => by cases f a <;> simp [Encodable.encode, Encodable.encodeSum])
private theorem eH5 {A B : Type} [Primcodable A] [Primcodable B] : Pr (@inl A B) :=
  Primrec.encode_iff.mp ((Primrec.nat_mul.comp (pc 2) Primrec.encode).of_eq fun _ => by
    simp [Encodable.encode, Encodable.encodeSum])
private theorem eG4 {A B : Type} [Primcodable A] [Primcodable B] : Pr (@inr A B) :=
  Primrec.encode_iff.mp ((pna.comp (Primrec.nat_mul.comp (pc 2) Primrec.encode)
    (pc 1)).of_eq fun _ => by simp [Encodable.encode, Encodable.encodeSum])
private theorem pFl {A B G : Type} [Primcodable A] [Primcodable B] [Primcodable G]
    {f : A → List B} {g : A → G} {h : A × (G × B) → G}
    (hf : Pr f) (hg : Pr g) (hh : Pr h) :
    Pr fun a => (f a).foldl (fun acc b => h (a, acc, b)) (g a) :=
  Primrec.list_foldl hf hg (show Primrec₂ fun a p => h (a, p) from hh)
private theorem pFr {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → γ} {h : α × (β × γ) → γ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => (f a).foldr (fun b acc => h (a, b, acc)) (g a) :=
  Primrec.list_foldr hf hg (show Primrec₂ fun a p => h (a, p) from hh)
private theorem pMap {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α × β → γ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a).map fun b => g (a, b) :=
  Primrec.list_map hf (show Primrec₂ fun a b => g (a, b) from hg)
private theorem pNR {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → ℕ} {g : α → β} {h : α × (ℕ × β) → β}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => Nat.rec (motive := fun _ => β) (g a) (fun k ih => h (a, k, ih)) (f a) :=
  Primrec.nat_rec' hf hg (show Primrec₂ fun a p => h (a, p) from hh)
private theorem eE8 {A B : Type} [Primcodable A] [Primcodable B]
    {f : A → List B} {g : A × B → Bool} (hf : Pr f) (hg : Pr g) :
    Pr fun a => (f a).any fun b => g (a, b) :=
  (pFr hf (pc false) (pOr.comp (hg.comp (pp p1 q12)) q22)).of_eq fun a => by
    induction f a with | nil => rfl | cons _ _ ih => simp [any_cons, ih]
private theorem eK8 {A B : Type} [Primcodable A] [Primcodable B]
    {f : A → List B} {g : A × B → Bool} (hf : Pr f) (hg : Pr g) :
    Pr fun a => (f a).all fun b => g (a, b) :=
  (eD6.comp (eE8 hf (eD6.comp hg))).of_eq fun a => by
    induction f a with | nil => rfl | cons _ _ ih => simp [all_cons, any_cons, ← ih]
private theorem pApp {α : Type} [Primcodable α] : Primrec₂ (@List.append α) := Primrec.list_append
private theorem pCons {α : Type} [Primcodable α] : Primrec₂ (@List.cons α) := Primrec.list_cons
private theorem pSing {α : Type} [Primcodable α] : Primrec (fun x : α => [x]) :=
  pCons.comp .id (pc [])
private theorem eD1? {A : Type} [Primcodable A] : Primrec₂ (fun (l : List A) (i : ℕ) => l[i]?) :=
  Primrec.list_getElem?
private theorem pFilt {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α × β → Bool} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a).filter fun b => g (a, b) :=
  (pFr hf (pc []) (pcd (hg.comp (pp p1 q12))
    (pCons.comp q12 q22) q22)).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons b _ ih =>
       change (bif g (a, b) then b :: _ else _) = List.filter _ (b :: _); rw [ih,
        List.filter_cons]; cases g (a, b) <;> rfl
private theorem pFlat {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α × β → List γ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a).flatMap fun b => g (a, b) :=
  (pFr hf (pc []) (pApp.comp (hg.comp (pp p1 q12)) q22)).of_eq
    fun a => by induction f a with
      | nil => rfl
      | cons b _ ih =>
       change g (a, b) ++ List.foldr _ [] _ = g (a,
        b) ++ List.flatMap _ _; rw [ih]
private theorem eJ5 {A : Type} [Primcodable A] : Pr (@isEmpty A) :=
  (pBeq.comp iW (pc 0)).of_eq fun l => by cases l <;> rfl
private theorem eE9 {A : Type} [Primcodable A] (d : A) :
    Primrec₂ (fun (l : List A) (i : ℕ) => (l[i]?).getD d) :=
  (pOpt eD1? (pc d) p2).of_eq fun ⟨l, i⟩ => by dsimp; cases l[i]? <;> rfl
private theorem eF1 : Pr (fun n : ℕ => 2 ^ n) :=
  (pNR .id (pc 1) (Primrec.nat_mul.comp q22 (pc 2))).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ _ ih => exact (aH (· * 2) ih).trans (fQ ..).symm
private theorem eL3 : Primrec₂ Nat.testBit :=
  (pBeq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp p1 (eF1.comp p2)) (pc 2))
    (pc 1)).of_eq fun ⟨m, k⟩ => by
      change Nat.beq (m / 2 ^ k % 2) 1 = m.testBit k
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
      have h2 : m / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by omega)
      rcases (by omega : m / 2 ^ k % 2 = 0 ∨ m / 2 ^ k % 2 = 1) with h | h <;> rw [h] <;> rfl
private theorem eH4 : Primrec₂ (@max ℕ _) :=
  (pcd pBle p2 p1).of_eq fun ⟨a, b⟩ => by
    cases h : Nat.ble a b
    · have hl : ¬ a ≤ b := fun l => by rw [aU.mpr l] at h; cases h
      exact (max_eq_left (Nat.le_of_not_le hl)).symm
    · exact (max_eq_right (aU.mp h)).symm
private theorem eL2 : Primrec₂ (@min ℕ _) :=
  (pcd pBle p1 p2).of_eq fun ⟨a, b⟩ => by
    cases h : Nat.ble a b
    · have hl : ¬ a ≤ b := fun l => by rw [aU.mpr l] at h; cases h
      exact (min_eq_right (Nat.le_of_not_le hl)).symm
    · exact (min_eq_left (aU.mp h)).symm
private theorem pRng : Primrec List.range :=
  (pNR .id (pc []) (pApp.comp q22 (pSing.comp q12))).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg (· ++ [n]) ih).trans List.range_succ.symm
private theorem eF3 {A B : Type} {f g : A → B → A} (h : ∀ a b, f a b = g a b) :
    ∀ (l : List B) (a : A), l.foldl f a = l.foldl g a
  | [], _ => rfl
  | b :: bs, a => by simp only [bU, ← h a b]; exact eF3 h bs (f a b)
private theorem pLkp2 : Primrec₂ (@List.lookup (ℕ × ℕ) ℕ _) := (pFr p2 (pc none) (pcd (pAnd.comp
      (pBeq.comp (p1.comp q11) (q11.comp q12))
      (pBeq.comp (p2.comp q11) (q21.comp q12)))
    (Primrec.option_some.comp (p2.comp q12)) q22)).of_eq fun ⟨k, l⟩ => by
    induction l with
    | nil => rfl
    | cons e l ih =>
      dsimp only [List.foldr_cons, List.lookup_cons]; rw [ih]
      have he : (k == e.1) = (Nat.beq k.1 e.1.1 && Nat.beq k.2 e.1.2) := by
       rcases k with ⟨a, b⟩; rcases e.1 with ⟨c, d⟩
       change (a == c && b == d) = (Nat.beq a c && Nat.beq b d)
       have hq : ∀ x y : ℕ, (x == y) = Nat.beq x y := fun x y => by
        cases h : Nat.beq x y
        · exact beq_eq_false_iff_ne.mpr fun z => by subst z; simp at h
        · exact beq_iff_eq.mpr (bF.mp h)
       rw [hq, hq]
      change (bif (Nat.beq k.1 e.1.1 && Nat.beq k.2 e.1.2) then _ else _) = lookup k (e :: l)
      rw [lookup_cons, he]; cases (Nat.beq k.1 e.1.1 && Nat.beq k.2 e.1.2) <;> rfl
private theorem yN : Primrec₂ natMem := eE8 p2 (pBeq.comp p2 q11)
private theorem eG9 : Primrec₂ natSub := eK8 p1 (yN.comp p2 q21)
private theorem eL0 : Primrec₂ maskTrans := pFilt p1 (eL3.comp q21 (cA q22))
private theorem eK2 : Pr (fun x : TL × List ℕ × List ℕ => reachStep x.1 x.2.1 x.2.2) :=
 pFilt q12 (pOr.comp (yN.comp p2 (cB q21)) (eE8 q11 (pAnd.comp (pAnd.comp (yN.comp q12 (cF q11))
 (yN.comp (cB q22) (cD q11))) (pBeq.comp (cB q22) q21))))
private theorem eH2 : Pr (fun x : ℕ × TL × List ℕ × ℕ => reachIn x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  (pNR p1 (pcd (yN.comp (cB q22) (cA q22)) (pSing.comp (cB q22)) (pc [])) (eK2.comp (pp (cA q21)
      (pp (cD q21) q22)))).of_eq fun ⟨f, t, C, s⟩ => by
    unfold reachIn; cases natMem s C <;> rfl
private theorem eG6 : Pr (fun x : ℕ × TL × List ℕ × ℕ => sccIn x.1 x.2.1 x.2.2.1 x.2.2.2) :=
 pFilt (cA q22) (pAnd.comp (yN.comp p2 (eH2.comp p1)) (yN.comp (cF q21) (eH2.comp (pp q11
 (pp (cA q21) (pp (cD q21) p2))))))
private theorem eE1 : Pr (fun x : ℕ × TL × List ℕ => sccAlpha x.1 x.2.1 x.2.2) :=
 pFilt (pRng.comp p1) (eE8 (cA q21) (pAnd.comp (pAnd.comp (yN.comp q12 (cF q11))
 (yN.comp (cB q22) (cF q11))) (pBeq.comp (cA q22) q21)))
private def eE3 (r : List ℕ × List ℕ) : ℕ := r.1.foldl (fun b' u => max b' ((r.2[u]?).getD 0)) 0
private theorem eG1 : Pr eE3 := pFl p1 (pc 0) (eH4.comp q12 ((eE9 0).comp q21 q22))
private def eC5 (z : (List ℕ × List ℕ) × List (List ℕ) × ℕ) : ℕ :=
 if z.1.2.isEmpty then 0 else 1 + z.1.2.foldl (fun b a =>
 max b (z.1.1.foldl (fun b' u => max b' (((z.2.1[z.2.2 - 2 ^ a]?).getD [])[u]?.getD 0)) 0)) 0
private theorem eG8 : Pr eC5 := (pcd (eJ5.comp q21) (pc 0) (pna.comp (pc 1)
    (pFl q21 (pc 0) (eH4.comp q12 (eG1.comp (pp (cA q11) ((eE9 []).comp (cA q21)
        (Primrec.nat_sub.comp (cB q21) (eF1.comp q22))))))))).of_eq
    fun z => by dsimp only [eC5, eE3]; cases z.1.2.isEmpty <;> rfl
private def eE0 (y : (ℕ × ℕ × TL × List ℕ) × ℕ) : List ℕ × List ℕ :=
  let K := sccIn y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2; (K, sccAlpha y.1.1 y.1.2.2.1 K)
private theorem eF5 : Pr (fun w : (ℕ × TL) × List ℕ => (w.2, sccAlpha w.1.1 w.1.2 w.2)) :=
 pp p2 (eE1.comp (pp q11 (pp q21 p2)))
private theorem eE6 : Pr (fun y : (ℕ × ℕ × TL × List ℕ) × ℕ =>
 sccIn y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2) := eG6.comp (pp (cA q21) (pp (cD q21) (pp (cF q21) p2)))
private theorem eH0 : Pr eE0 := eF5.comp (pp (pp q11 (cD q21)) eE6)
private def eH9 (x : ℕ × ℕ × TL × List ℕ) : List (List ℕ × List ℕ) :=
 (List.range x.2.1).map fun v => eE0 (x, v)
private theorem eK3 : Pr eH9 := pMap (pRng.comp q12) eH0
private def eJ0 (z : (List (List ℕ) × ℕ) × List (List ℕ × List ℕ)) : List ℕ :=
 z.2.map fun ks => eC5 (ks, z.1)
private theorem eK4 : Pr eJ0 := pMap p2 (eG8.comp (pp p2 q11))
private theorem eH8 : Pr (fun x : ℕ × ℕ × TL × List ℕ => sccRankTable x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  (pFl (pRng.comp (eF1.comp p1)) (pc []) (pApp.comp q12 (pSing.comp
    (eK4.comp (pp p2 (eK3.comp (pp q11 (pp (cA q21) (pp (eL0.comp (cD q21) q22)
        (cF q21)))))))))).of_eq fun ⟨n, q, tr, C⟩ => by
    dsimp only [sccRankTable, eJ0, eH9, eE0, eC5]; congr 1; funext tbl m; simp [List.map_map]
private theorem eF0 : Primrec₂ expPolyLt := by
 let cmp (a b : ℕ × ℕ) (r : Bool) : Bool :=
  cond (Nat.blt a.1 b.1) true (cond (Nat.blt b.1 a.1) false
   (cond (Nat.blt a.2 b.2) true (cond (Nat.blt b.2 a.2) false r)))
 have hc : Pr (fun x : (ℕ × ℕ) × (ℕ × ℕ) × Bool => cmp x.1 x.2.1 x.2.2) :=
  pcd (pBlt.comp q11 (cA q12)) (pc true)
   (pcd (pBlt.comp (cA q12) q11) (pc false) (pcd (pBlt.comp q21 (cB q12)) (pc true)
     (pcd (pBlt.comp (cB q12) q21) (pc false) q22)))
 let st (p q : EP) (i : ℕ) (r : Bool) : Bool :=
  Option.casesOn p[i]? (Option.casesOn q[i]? false fun _ => true)
   fun a => Option.casesOn q[i]? false fun b => cmp a b r
 refine (pFr (pRng.comp (dW.comp (eH4.comp (iW.comp p1) (iW.comp p2)))) (pc false)
  (pOpt (eD1?.comp q11 q12) (pOpt (eD1?.comp q21 q12) (pc false) (pc true))
   (pOpt (eD1?.comp (cB q11) (cA q21)) (pc false) (hc.comp (pp q21 (pp p2 (cF q11))))))).of_eq ?_
 rintro ⟨p, q⟩
 let rec h : ∀ k i r, p.length - i < k →
  ((List.range k).map (· + i)).foldr (st p q) r = expPolyLt (p.drop i) (q.drop i) := by
  intro k; induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro i r h
    have hr : (List.range (k + 1)).map (· + i) = i :: (List.range k).map (· + (i + 1)) := by
     rw [range_succ_eq_map, dZ, Nat.zero_add, iN]
     exact congrArg (i :: ·) (map_congr_left fun m _ => by dsimp; omega)
    rw [hr, foldr_cons]; by_cases hp : i < p.length <;> by_cases hq : i < q.length
    · rw [ih (i + 1) r (by omega), dP hp, dP hq]
      rcases e1 : p[i] with ⟨d1, c1⟩; rcases e2 : q[i] with ⟨d2, c2⟩
      simp only [st, aK hp, aK hq, e1, e2, cmp, expPolyLt, ← aW]
      cases d1.blt d2 <;> cases d2.blt d1 <;> cases c1.blt c2 <;> cases c2.blt c1 <;> rfl
    · simp only [st, aK hp, getElem?_eq_none (iC hq), dP hp, drop_eq_nil_of_le (iC hq)]; rfl
    · simp only [st, getElem?_eq_none (iC hp), aK hq, drop_eq_nil_of_le (iC hp), dP hq]; rfl
    · simp only [st, getElem?_eq_none (iC hp), getElem?_eq_none (iC hq), drop_eq_nil_of_le (iC hp),
       drop_eq_nil_of_le (iC hq)]; rfl
 simpa using h (max p.length q.length + 1) 0 false (by omega)
private theorem eK5 : Primrec₂ expPolyEq := pAnd.comp (eD6.comp eF0) (eD6.comp (eF0.comp p2 p1))
private theorem eK1 : Pr (fun x : ℕ × ℕ × EP => oW x.1 x.2.1 x.2.2) := by
 refine (cB (pFr q22 (pp (pc []) (pcd (pBeq.comp q12 (pc 0)) (pc []) (pSing.comp (pp p1 q12))))
  (pp (pCons.comp q12 (cA q22)) (pcd (pBeq.comp (cA q21) (pc 0)) (pCons.comp q12 (cA q22))
    (pcd (pBlt.comp (cA q12) q11) (pCons.comp (pp q11 (cA q21)) (pCons.comp q12 (cA q22)))
     (pcd (pBeq.comp q11 (cA q12)) (pCons.comp (pp (cA q12) (pna.comp (cB q12) (cA q21))) (cA q22))
      (pCons.comp q12 (cB q22)))))))).of_eq fun ⟨d, c, p⟩ => ?_
 let h3 (b : ℕ × ℕ) (acc : EP × EP) : EP × EP :=
  (b :: acc.1, bif c.beq 0 then b :: acc.1 else bif b.1.blt d then (d, c) :: b :: acc.1
   else bif d.beq b.1 then (b.1, b.2 + c) :: acc.1 else b :: acc.2)
 let bS : EP × EP := ([], bif c.beq 0 then [] else [(d, c)])
 change (p.foldr h3 bS).2 = oW d c p
 suffices h : (p.foldr h3 bS).1 = p ∧ (p.foldr h3 bS).2 = oW d c p from h.2
 induction p with
 | nil =>
   refine ⟨rfl, ?_⟩; dsimp [bS, oW, expPolyInsert]; cases hc : c.beq 0
   · rw [if_neg fun e => by subst e; cases hc]; rfl
   · rw [if_pos (bF.mp hc)]; rfl
 | cons t rs ih =>
   rcases t with ⟨d', c'⟩; refine ⟨aH ((d', c') :: ·) ih.1, ?_⟩
   dsimp only [foldr_cons, h3, oW, expPolyInsert]; rw [ih.1, ih.2]; by_cases h0 : c = 0
   · subst h0; rfl
   · have hb0 : c.beq 0 = false := bG.mpr fun e => h0 (bF.mp e)
     rw [hb0, if_neg h0]; dsimp only [cond]; cases h1 : d'.blt d
     · have n1 : ¬ d' < d := fun l => by rw [aW.mpr l] at h1; cases h1
       rw [if_neg n1]; dsimp only [cond]; cases h2 : d.beq d'
       · rw [if_neg fun e => by rw [bF.mpr e] at h2; cases h2]
       · rw [if_pos (bF.mp h2)]
     · rw [if_pos (aW.mp h1)]
private theorem eG2 : Pr (fun x : ℕ × TL × CA => atomAlpha x.1 x.2.1 x.2.2) :=
  (eE4 q22 (pSing.comp p2) (eE1.comp (pp q11 (pp (cA q21) q12)))).of_eq
    fun ⟨_, _, a⟩ => by cases a <;> rfl
private theorem eD9 : Primrec₂ (fun (row : List ℕ) (A : CA) =>
    match A with | inl _ => 0 | inr (_, p, _) => (row[p]?).getD 0) :=
  (eE4 p2 (pc 0) ((eE9 0).comp q11 (cA q22))).of_eq
    fun ⟨_, a⟩ => by cases a <;> rfl
private theorem eK0 : Pr (fun x : ℕ × TL × Chain × ℕ × ℕ =>
 intervalAlpha (atomAlpha x.1 x.2.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2) := pFlat (Primrec.list_take.comp
 (Primrec.nat_sub.comp (dW.comp (cF q22)) (cD q22)) (Primrec.list_drop.comp (cD q22) (cA q22)))
 (eG2.comp (pp q11 (pp (cA q21) p2)))
private theorem eH6 : Pr (fun x : ℕ × TL × List ℕ × Chain × ℕ × ℕ =>
    let rk : CA → ℕ := fun | inl _ => 0 | inr (_, p, _) => (x.2.2.1[p]?).getD 0
    chainIndepAt (atomAlpha x.1 x.2.1) rk x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
 have lO : Pr (fun x : ℕ × TL × List ℕ × Chain × ℕ × ℕ => min x.2.2.2.2.1 x.2.2.2.2.2) :=
  eL2.comp (cD (cB q22)) (cF (cB q22))
 have h0 : Pr (fun x : ℕ × TL × List ℕ × Chain × ℕ × ℕ => max x.2.2.2.2.1 x.2.2.2.2.2) :=
  eH4.comp (cD (cB q22)) (cF (cB q22))
 have hP : Pr (fun x : ℕ × TL × List ℕ × Chain × ℕ × ℕ => x.2.2.2.1) := cD q22
 have hx : Pr (fun y : ((ℕ × TL × List ℕ × Chain × ℕ × ℕ) × CA) × CA =>
  y.1.1) := cA p1
 have h3 := eD9.comp (cA (cF hx)) q21; have h4 := eD9.comp (cD (cB hx)) p2
 have hU := eK0.comp (pp (cA hx) (pp (cD hx) (pp (hP.comp hx) (pp (lO.comp hx) (h0.comp hx)))))
 have h5 := eG2.comp (pp (cA hx) (pp (cD hx) q21)); have h6 := eG2.comp (pp (cA hx) (pp (cD hx) p2))
 refine (pcd (pBeq.comp lO h0) (pc false) (pOpt (eD1?.comp hP lO) (pc false)
  (pOpt (eD1?.comp (hP.comp p1) (h0.comp p1)) (pc false)
   (pcd (pBlt.comp h4 h3) (eD6.comp (eG9.comp hU h5))
    (pcd (pBlt.comp h3 h4) (eD6.comp (eG9.comp hU h6))
     (eD6.comp (pAnd.comp (eG9.comp hU h5) (eG9.comp hU h6)))))))).of_eq fun x => ?_
 dsimp only [chainIndepAt]; cases Nat.beq (min x.2.2.2.2.1 x.2.2.2.2.2)
  (max x.2.2.2.2.1 x.2.2.2.2.2)
 · cases x.2.2.2.1[min x.2.2.2.2.1 x.2.2.2.2.2]?
   · rfl
   · cases x.2.2.2.1[max x.2.2.2.2.1 x.2.2.2.2.2]?
     · rfl
     · dsimp only; rcases h1 : Nat.blt _ _ <;> rcases h2 : Nat.blt _ _ <;> rfl
 · rfl
private theorem eH3 : Pr (fun y : (ℕ × TL × List ℕ × Chain) × (List ℕ × ℕ) × ℕ =>
    let rk : CA → ℕ := fun | inl _ => 0 | inr (_, p, _) => (y.1.2.2.1[p]?).getD 0
    match y.1.2.2.2[y.2.2]? with
    | none => y.2.1.1
    | some A => if rk A == y.2.1.2 &&
        y.2.1.1.all (chainIndepAt (atomAlpha y.1.1 y.1.2.1) rk y.1.2.2.2 y.2.2)
        then y.2.1.1 ++ [y.2.2] else y.2.1.1) := by
 have hok : Pr (fun y : (ℕ × TL × List ℕ × Chain) × (List ℕ × ℕ) × ℕ =>
  let rk : CA → ℕ := fun | inl _ => 0 | inr (_, p, _) => (y.1.2.2.1[p]?).getD 0
  y.2.1.1.all (chainIndepAt (atomAlpha y.1.1 y.1.2.1) rk y.1.2.2.2 y.2.2)) :=
  eK8 (cA q12) (eH6.comp (pp (cA q11) (pp (cD q11) (pp (cA (cF q11))
    (pp (cF (cB q11)) (pp (cB q21) p2))))))
 have h0 : Pr (fun y : (ℕ × TL × List ℕ × Chain) × (List ℕ × ℕ) × ℕ =>
  y.2.1.1) := cA q12
 exact (pOpt (eD1?.comp (cF q21) q22) h0 (pcd (pAnd.comp (pBeq.comp (eD9.comp (cD (cB q11)) p2)
   (cE q21)) (hok.comp p1))
   (pApp.comp (h0.comp p1) (pSing.comp (cB q21))) (h0.comp p1))).of_eq
  fun ⟨⟨n, tr, row, P⟩, ⟨kp, r⟩, i⟩ => by
   cases P[i]? with
   | none => rfl
   | some A =>
     rcases A with _ | ⟨_, p, _⟩ <;> simp [Bool.cond_eq_ite, beq_eq]
private theorem eH7 : Pr (fun z : List ℕ × Chain × List ℕ =>
    let rk : CA → ℕ := fun | inl _ => 0 | inr (_, p, _) => (z.1[p]?).getD 0
    oU rk z.2.1 z.2.2) := by
 have rK : Pr (fun y : ((List ℕ × Chain × List ℕ) × EP × ℕ) × CA =>
  match y.2 with | inl _ => 0 | inr (_, p, _) => (y.1.1.1[p]?).getD 0) :=
  eD9.comp (cA q11) p2
 exact (pFl q22 (pc []) (pOpt (eD1?.comp (cA q21) q22) q12 (pcd (pBlt.comp (pc 0) rK)
   (eK1.comp (pp (Primrec.pred.comp rK) (pp (pc 1) (cA q21))))
   (cA q21)))).of_eq fun ⟨row, P, J⟩ =>
  by dsimp only [oU, indexSetExp, oW]; congr 1; funext acc i; cases P[i]? with
   | none => rfl
   | some A => rcases A with _ | ⟨_, p, _⟩ <;> simp [Bool.cond_eq_ite, blt_eq]
private theorem eJ8 : Pr (fun x : ℕ × TL × List ℕ × Chain =>
    let rk : CA → ℕ := fun | inl _ => 0 | inr (_, p, _) => (x.2.2.1[p]?).getD 0
    chainGreedyExpWith x.1 (atomAlpha x.1 x.2.1) rk x.2.2.2) := by
 have h0 : Pr (fun x : (ℕ × TL × List ℕ × Chain) × List ℕ × ℕ =>
  let rk : CA → ℕ := fun | inl _ => 0 | inr (_, p, _) => (x.1.2.2.1[p]?).getD 0
  rF (atomAlpha x.1.1 x.1.2.1) rk x.1.2.2.2 x.2.1 x.2.2) :=
  (pFl (pRng.comp (iW.comp (cF q21))) q12 (eH3.comp (pp q11 (pp (pp q12 (cB q21)) q22)))).of_eq
   fun ⟨⟨n, tr, row, P⟩, kp, r⟩ => by
    dsimp only [greedyRankPass]; congr 1; funext acc i; cases P[i]? with
    | none => rfl | some A =>
      dsimp only; congr 1
 have hJ : Pr (fun x : ℕ × TL × List ℕ × Chain =>
  let rk : CA → ℕ := fun | inl _ => 0 | inr (_, p, _) => (x.2.2.1[p]?).getD 0
  ((List.range x.1).reverse.map Nat.succ).foldl
   (rF (atomAlpha x.1 x.2.1) rk x.2.2.2) []) :=
  pFl (pMap (Primrec.list_reverse.comp (pRng.comp p1)) (dW.comp p2)) (pc []) h0
 exact eH7.comp (pp (cA q22) (pp (cB q22) hJ))
private theorem eE7 : Primrec₂ wpSubset := by
 let st (P Q : WP) (ij : ℕ × ℕ) : ℕ × ℕ :=
  Option.casesOn P[ij.1]? ij fun a => Option.casesOn Q[ij.2]? ij fun b =>
   Sum.casesOn a (fun c => Sum.casesOn b (fun c' => (cond (c.beq c') (ij.1 + 1) ij.1, ij.2 + 1))
    fun T => cond (natMem c T) (ij.1 + 1, ij.2) (ij.1, ij.2 + 1))
    fun S => Sum.casesOn b (fun _ => (ij.1, ij.2 + 1))
     fun T => cond (natSub S T) (ij.1 + 1, ij.2) (ij.1, ij.2 + 1)
 have hab : Pr (fun z : (ℕ × ℕ) × WPAtom × WPAtom =>
  Sum.casesOn (motive := fun _ => ℕ × ℕ) z.2.1
   (fun c => Sum.casesOn (motive := fun _ => ℕ × ℕ) z.2.2
    (fun c' => (bif c.beq c' then z.1.1 + 1 else z.1.1, z.1.2 + 1))
    fun T => bif natMem c T then (z.1.1 + 1, z.1.2) else (z.1.1, z.1.2 + 1))
   fun S => Sum.casesOn (motive := fun _ => ℕ × ℕ) z.2.2 (fun _ => (z.1.1, z.1.2 + 1))
    fun T => bif natSub S T then (z.1.1 + 1, z.1.2) else (z.1.1, z.1.2 + 1)) := by
  have hi {B G} [Primcodable B] [Primcodable G] :
   Pr (fun w : (((ℕ × ℕ) × WPAtom × WPAtom) × B) × G => w.1.1.1.1) := cC q11
  have hj {B G} [Primcodable B] [Primcodable G] :
   Pr (fun w : (((ℕ × ℕ) × WPAtom × WPAtom) × B) × G => w.1.1.1.2) := cE q11
  exact eE4 q12
   (eE4 (cB q21) (pp (pcd (pBeq.comp q21 p2) (dW.comp hi) hi) (dW.comp hj))
    (pcd (yN.comp q21 p2) (pp (dW.comp hi) hj) (pp hi (dW.comp hj))))
   (eE4 (cB q21) (pp hi (dW.comp hj))
    (pcd (eG9.comp q21 p2) (pp (dW.comp hi) hj) (pp hi (dW.comp hj))))
 refine (pBle.comp (iW.comp p1) (cA (pNR (pna.comp (iW.comp p1) (iW.comp p2)) (pc (0, 0))
  (pOpt (eD1?.comp q11 (cA q22)) q22 (pOpt (eD1?.comp (cB q11) (cF q21)) (cB q21)
    (hab.comp (pp (cF q11) (pp q21 p2)))))))).of_eq fun ⟨P, Q⟩ => ?_
 let it (s : ℕ × ℕ) (m : ℕ) : ℕ × ℕ := Nat.rec s (fun _ => st P Q) m
 have hc m s : it s (m + 1) = it (st P Q s) m := by
  induction m with | zero => rfl | succ _ ih => exact aH (st P Q) ih
 have hf m i j (h : P[i]? = none ∨ Q[j]? = none) : it (i, j) m = (i, j) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change st P Q (it (i, j) m) = _; rw [ih]; rcases h with h | h <;> simp [st,
                                                                h]; cases P[i]? <;> rfl
 have go : ∀ k i j, P.length - i + (Q.length - j) ≤ k →
  P.length.ble (it (i, j) k).1 = wpSubsetAux k (P.drop i) (Q.drop j) := by
  intro k; induction k with
  | zero =>
    intro i j _
    have h : P.length ≤ i := by omega
    rw [drop_eq_nil_of_le h]; exact aU.mpr h
  | succ k go =>
    intro i j hk
    by_cases hp : i < P.length
    · by_cases hq : j < Q.length
      · have dp := dP hp; have dq := dP hq; rw [hc, dp, dq]
        have sT : st P Q (i, j) = match P[i], Q[j] with
         | .inl c, .inl c' => (cond (c.beq c') (i + 1) i, j + 1)
         | .inl c, .inr T => cond (natMem c T) (i + 1, j) (i, j + 1)
         | .inr _, .inl _ => (i, j + 1)
         | .inr S, .inr T => cond (natSub S T) (i + 1, j) (i, j + 1) := by
         simp only [st, aK hp, aK hq]; cases P[i] <;> cases Q[j] <;> rfl
        rw [sT]
        rcases ep : P[i] with c | S <;> rcases eq : Q[j] with c' | T <;>
         (rw [ep] at dp; rw [eq] at dq; dsimp only [wpSubsetAux])
        · cases c.beq c' <;> simp only [cond, reduceIte, aZ, ← dp] <;> exact go _ _ (by omega)
        · cases natMem c T <;> simp only [cond, reduceIte, aZ, ← dp, ← dq] <;> exact go _ _ (by
           omega)
        · rw [← dp]; exact go _ _ (by omega)
        · cases natSub S T <;> simp only [cond, reduceIte, aZ, ← dp, ← dq] <;> exact go _ _ (by
           omega)
      · have hj := iC hq
        rw [hf (k + 1) i j (Or.inr (getElem?_eq_none hj)), dP hp, drop_eq_nil_of_le hj, wpSubsetAux]
        exact bG.mpr fun h => absurd (aU.mp h) (by omega)
    · have hi := iC hp
      rw [hf (k + 1) i j (Or.inl (getElem?_eq_none hi)), drop_eq_nil_of_le hi, wpSubsetAux]
      exact aU.mpr hi
 simpa [wpSubset, it, st] using go (P.length + Q.length) 0 0 (by omega)
private theorem eK9 : Primrec₂ wpEquiv := pAnd.comp eE7 (eE7.comp p2 p1)
private theorem eJ3 : Pr (fun x : List IC × IC =>
    insertIdealClass x.2.1 x.2.2 x.1) := by
 let st (c x : IC) (p : List IC × List IC) :
  List IC × List IC :=
  (x :: p.1, cond (wpEquiv c.1 x.1) ((x.1, cond (expPolyLt x.2 c.2) c.2 x.2) :: p.1) (x :: p.2))
 refine (cB (pFr p1 (pp (pc []) (pSing.comp p2)) (pp (pCons.comp q12 (cA q22))
   (pcd (eK9.comp (cA q21) (cA q12)) (pCons.comp (pp (cA q12) (pcd (eF0.comp (cB q12) (cB q21))
      (cB q21) (cB q12))) (cA q22))
    (pCons.comp q12 (cB q22)))))).of_eq fun ⟨cs, W, e⟩ => by
  have h : ∀ xs : List IC,
   xs.foldr (st (W, e)) ([], [(W, e)]) = (xs, insertIdealClass W e xs) := by
   intro xs; induction xs with
   | nil => rfl
   | cons x xs ih =>
     rcases x with ⟨W', e'⟩; dsimp only [foldr_cons, insertIdealClass]
     rw [ih]; dsimp only [st]; cases wpEquiv W W' <;> cases expPolyLt e' e <;> rfl
  exact aH Prod.snd (h cs)
private theorem eJ7 : Pr mergeIdealClasses := pFl .id (pc []) (eJ3.comp p2)
private theorem eL1 : Pr peelClasses := by
 have mX : Pr maxClassExp := (pFl .id (pc []) (pcd (eF0.comp q12 (cB q22))
   (cB q22) q12)).of_eq fun cs =>
   eF3 (fun b c => by dsimp; cases expPolyLt b c.2 <;> rfl) cs []
 have h0 : Pr (fun z : List IC × ℕ × List IC × OrdCNF => z.2.2.1) := cA q22
 have h2 := pFilt h0 (eK5.comp q22 (mX.comp (h0.comp p1)))
 have rM := pFilt h0 (eD6.comp (eE8 (h2.comp p1) (eE7.comp (cA q21) q12)))
 refine (cB (pNR iW (pp .id (pc ([] : OrdCNF))) (pcd (eJ5.comp h0) q22 (pp rM (pApp.comp (cB q22)
   (pSing.comp (pp (mX.comp h0) (iW.comp h2)))))))).of_eq fun cs => ?_
 let st (s : List IC × OrdCNF) : List IC × OrdCNF :=
  cond s.1.isEmpty s (let e := maxClassExp s.1
   let em := s.1.filter fun c => expPolyEq c.2 e
   (s.1.filter fun c => !em.any fun m => wpSubset c.1 m.1, s.2 ++ [(e, em.length)]))
 have hc : ∀ k s, Nat.rec (motive := fun _ => List IC × OrdCNF) s (fun _ => st) (k + 1) =
  Nat.rec (motive := fun _ => List IC × OrdCNF) (st s) (fun _ => st) k :=
  fun k s => by induction k with | zero => rfl | succ _ ih => exact aH st ih
 have h : ∀ k xs h1, (Nat.rec (motive := fun _ => List IC × OrdCNF)
  (xs, h1) (fun _ => st) k).2 = h1 ++ peelClassesAux k xs := by
  intro k; induction k with
  | zero => intro xs h1; simp [peelClassesAux]
  | succ k ih =>
    intro xs h1; rw [hc]; dsimp only [st, peelClassesAux]; cases he : xs.isEmpty
    · simp only [cond_false, aZ, ↓reduceIte]; rw [ih, aJ, sng]
    · simp only [cond_true, ↓reduceIte, jJ]
      clear ih; induction k with
      | zero => rfl
      | succ _ ihk => rw [hc]; dsimp only [st]; rw [he]; exact ihk
 exact (h cs.length cs []).trans (nil_append _)
private abbrev CIt := Chain ⊕ Chain × List ℕ × ℕ
private def eE2 (pre : Chain) (nt : Bool) (K : List ℕ) (p : ℕ) (ac : List ℕ) : List CIt :=
 ((cond nt K [p]).filter fun p' => natMem p' ac).map fun p' =>
 inl (pre ++ cond nt [inr (K, p, p')] [])
private def cGo (pre : Chain) (nt : Bool) (K : List ℕ) (p : ℕ) (rm : List ℕ) (tr : TL) : List CIt :=
 (cond nt K [p]).flatMap fun p' =>
 (tr.filter fun e => Nat.beq e.1 p' && natMem e.2.2 rm).map fun e =>
 inr ((pre ++ cond nt [inr (K, p, p')] []) ++ [inl e.2.1], rm, e.2.2)
private def eJ4 (cfg : ℕ × ℕ × TL × List ℕ) (b : Chain × List ℕ × ℕ) : List CIt :=
  let K := sccIn cfg.2.1 cfg.2.2.1 b.2.1 b.2.2
  let nt := !(sccAlpha cfg.1 cfg.2.2.1 K).isEmpty
  eE2 b.1 nt K b.2.2 cfg.2.2.2 ++ cGo b.1 nt K b.2.2 (b.2.1.filter fun u => !natMem u K) cfg.2.2.1
private def zJ (cfg : ℕ × ℕ × TL × List ℕ) : CIt → List CIt
  | inl P => [inl P]
  | inr b => eJ4 cfg b
private def eJ9 (M : NC) : TL :=
 M.2.2.1.filter fun e => Nat.blt e.1 M.2.1 && Nat.blt e.2.1 M.1 && Nat.blt e.2.2 M.2.1
private def cGd (M : NC) : List ℕ :=
  let q := M.2.1; let Q := List.range q; let tr0 := eJ9 M
  Q.filter fun u =>
    (M.2.2.2.1.any fun s => Nat.blt s q && natMem u (reachIn q tr0 Q s)) &&
    (M.2.2.2.2.any fun r => Nat.blt r q && natMem r (reachIn q tr0 Q u))
private def eJ6 (M : NC) : TL :=
  let gd := cGd M; (eJ9 M).filter fun e => natMem e.1 gd && natMem e.2.2 gd
private theorem eF6 : Pr (fun u : Chain × Bool × List ℕ × ℕ × List ℕ =>
 eE2 u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2) := pMap (pFilt (pcd q12 (cA q22) (pSing.comp (cD q22)))
 (yN.comp p2 (cF (cB q21)))) (eH5.comp (pApp.comp q11 (pcd (cA q21)
 (pSing.comp (eG4.comp (pp (cD q21) (pp (cA (cF q21)) p2)))) (pc []))))
private theorem eG5 : Pr (fun w : (Chain × Bool × List ℕ × ℕ × List ℕ) × ℕ × ℕ × ℕ =>
 (inr ((w.1.1 ++ cond w.1.2.1 [inr (w.1.2.2.1, w.1.2.2.2.1, w.2.1)] []) ++
 [inl w.2.2.1], w.1.2.2.2.2, w.2.2.2) : CIt)) :=
 eG4.comp (pp (pApp.comp (pApp.comp q11 (pcd (cA q21) (pSing.comp (eG4.comp (pp (cD q21)
 (pp (cA (cF q21)) q12)))) (pc []))) (pSing.comp (eH5.comp (cA q22)))) (pp (cF (cB q21)) (cB q22)))
private theorem eH1 : Pr (fun u : (Chain × Bool × List ℕ × ℕ × List ℕ) × TL =>
 cGo u.1.1 u.1.2.1 u.1.2.2.1 u.1.2.2.2.1 u.1.2.2.2.2 u.2) := pFlat (pcd (cA q21) (cD q21)
 (pSing.comp (cA (cF q21)))) (pMap (pFilt q21 (pAnd.comp (pBeq.comp q12 q21) (yN.comp (cB q22)
 (cF (cB (cE q11)))))) (eG5.comp (pp (cA q11) (pp q21 (pp (cA q22) (cB q22))))))
private theorem eF4 : Pr (fun w : ((TL × List ℕ) × (Chain × List ℕ × ℕ)) × (List ℕ × Bool) =>
 eE2 w.1.2.1 w.2.2 w.2.1 w.1.2.2.2 w.1.1.2 ++
 cGo w.1.2.1 w.2.2 w.2.1 w.1.2.2.2 (w.1.2.2.1.filter fun u => !natMem u w.2.1) w.1.1.1) := pApp.comp
 (eF6.comp (pp (cA q21) (pp q22 (pp q12 (pp (cF q21) (cB q11))))))
 (eH1.comp (pp (pp (cA q21) (pp q22 (pp q12 (pp (cF q21)
 (pFilt (cD q21) (eD6.comp (yN.comp p2 (cA q21)))))))) (cA q11)))
private theorem eF9 : Pr (fun v : ((ℕ × TL × List ℕ) × (Chain × List ℕ × ℕ)) × List ℕ =>
 eE2 v.1.2.1 (!(sccAlpha v.1.1.1 v.1.1.2.1 v.2).isEmpty) v.2 v.1.2.2.2 v.1.1.2.2 ++
 cGo v.1.2.1 (!(sccAlpha v.1.1.1 v.1.1.2.1 v.2).isEmpty) v.2 v.1.2.2.2
 (v.1.2.2.1.filter fun u => !natMem u v.2) v.1.1.2.1) := eF4.comp (pp (pp (cB q11) q21)
 (pp p2 (eD6.comp (eJ5.comp (eE1.comp (pp (cA q11) (pp (cD q11) p2)))))))
private theorem eG3 : Pr (fun z : (ℕ × ℕ × TL × List ℕ) × (Chain × List ℕ × ℕ) => eJ4 z.1 z.2) :=
 eF9.comp (pp (pp (pp q11 (cB q21)) p2) (eG6.comp (pp (cA q21) (pp (cD q21)
 (pp (cA q22) (cB q22))))))
private theorem eF8 : Pr (fun y : (ℕ × ℕ × TL × List ℕ) × CIt => zJ y.1 y.2) :=
  (eE4 p2 (pSing.comp (eH5.comp p2)) (eG3.comp (pp q11 p2))).of_eq
    fun ⟨_, it⟩ => by cases it <;> rfl
private theorem eK7 : Pr condenseNFA := by
 have h0 : Pr eJ9 := pFilt (cA q22) (pAnd.comp (pAnd.comp (pBlt.comp q12 (cA q21))
   (pBlt.comp (cA q22) q11))
  (pBlt.comp (cB q22) (cA q21)))
 have h4 : Pr (fun M : NC => M.2.2.2.1.filter (Nat.blt · M.2.1)) :=
  pFilt (cD q22) (pBlt.comp p2 (cA q21))
 have h5 : Pr (fun M : NC => M.2.2.2.2.filter (Nat.blt · M.2.1)) :=
  pFilt (cF q22) (pBlt.comp p2 (cA q21))
 have h1 : Pr cGd := (pFilt (pRng.comp q12) (pAnd.comp
  (eE8 (h4.comp p1) (yN.comp q21 (eH2.comp (pp (cD q11)
   (pp (h0.comp q11) (pp (pRng.comp (cD q11)) p2))))))
  (eE8 (h5.comp p1) (yN.comp p2 (eH2.comp (pp (cD q11) (pp (h0.comp q11)
    (pp (pRng.comp (cD q11)) q21)))))))).of_eq
  fun M => by simp only [cGd, any_filter]
 have h2 : Pr eJ6 := pFilt h0 (pAnd.comp (yN.comp q12 (h1.comp p1)) (yN.comp (cB q22) (h1.comp p1)))
 have h6 : Pr (fun M : NC => (M.1, M.2.1, eJ6 M, M.2.2.2.2.filter fun r => natMem r (cGd M))) :=
  pp p1 (pp q12 (pp h2 (pFilt (cF q22) (yN.comp p2 (h1.comp p1)))))
 have hN : Pr (fun M : NC =>
  (M.2.2.2.1.filter fun s => natMem s (cGd M)).map fun s => (inr ([], cGd M, s) : CIt)) :=
  pMap (pFilt (cD q22) (yN.comp p2 (h1.comp p1)))
   (eG4.comp (pp (pc []) (pp (h1.comp p1) p2)))
 have h7 := pFlat (pNR q12 hN (pFlat q22
  (eF8.comp (pp (h6.comp q11) p2)))) (eE4 p2 (pSing.comp p2) (pc []))
 refine (pp h2 h7).of_eq fun ⟨n, q, tr, init, h8⟩ => Prod.ext rfl ?_
 let gd := cGd (n, q, tr, init, h8); let trG := eJ6 (n, q, tr, init, h8)
 let acG := h8.filter fun r => natMem r gd
 let cfg : ℕ × ℕ × TL × List ℕ := (n, q, trG, acG)
 let h3 : CIt → List Chain := fun it => Sum.casesOn it (fun P => [P]) fun _ => []
 have fL : ∀ m (ws : List CIt), Nat.rec (motive := fun _ => List CIt) ws
  (fun _ xs => xs.flatMap (zJ cfg)) m =
  ws.flatMap fun it => Nat.rec (motive := fun _ => List CIt) [it]
   (fun _ xs => xs.flatMap (zJ cfg)) m := by
  intro m; induction m with
  | zero => intro ws; simp
  | succ m ih => intro ws; change (Nat.rec (motive :=
     fun _ => List CIt) ws _ m).flatMap _ = _; rw [ih, flatMap_assoc]
 have h9 : ∀ m (P : Chain), Nat.rec (motive := fun _ => List CIt) [inl P]
  (fun _ xs => xs.flatMap (zJ cfg)) m = [inl P] := by
  intro m P; induction m with
  | zero => rfl
  | succ _ ih => change (Nat.rec (motive := fun _ => List CIt) _ _ _).flatMap _ = _; rw [ih]; rfl
 have hc : ∀ m (ws : List CIt), Nat.rec (motive := fun _ => List CIt) ws
  (fun _ xs => xs.flatMap (zJ cfg)) (m + 1) =
  Nat.rec (motive := fun _ => List CIt) (ws.flatMap (zJ cfg))
   (fun _ xs => xs.flatMap (zJ cfg)) m := by
  intro m ws; induction m with | zero => rfl | succ _ im => exact aH (flatMap (zJ cfg)) im
 have go : ∀ k (g0 : Chain) (rm : List ℕ) (p : ℕ),
  (Nat.rec (motive := fun _ => List CIt) [inr (g0, rm, p)]
   (fun _ xs => xs.flatMap (zJ cfg)) k).flatMap h3 =
  (condenseFrom n q trG acG k rm p).map (g0 ++ ·) := by
  intro k; induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro g0 rm p; rw [hc, flatMap_cons, flatMap_nil, jJ, fL, flatMap_assoc]
    simp only [zJ, eJ4, eE2, cGo, condenseFrom, cfg, Bool.cond_eq_ite,
     flatMap_append, map_append, jL, iN,
     flatMap_assoc, map_flatMap]
    have g1 : ∀ {A B} (l : List A) (f g : A → List B), (∀ a,
      f a = g a) → l.flatMap f = l.flatMap g :=
     fun l f g h => aH (l.flatMap ·) (funext h)
    congr 1
    · have hms : ∀ {A B} (l : List A) (f : A → List B) (g : A → B), (∀ a,
       f a = [g a]) → l.flatMap f = l.map g := by
       intro _ _ l f g h; induction l with | nil => rfl | cons a l il => simp [h a, il]
      refine hms _ _ _ fun p' => ?_
      change (Nat.rec (motive := fun _ => List CIt) [inl _] _ k).flatMap h3 = _; rw [h9]; rfl
    · refine g1 _ _ _ fun p' => g1 _ _ _ fun e => ?_
      change (Nat.rec (motive := fun _ => List CIt) [inr _] _ k).flatMap h3 = _; rw [ih]
      simp [Function.comp_def, append_assoc]
 change (Nat.rec (motive := fun _ => List CIt) _ (fun _ xs => xs.flatMap (zJ cfg)) q).flatMap h3 =
  (init.filter fun s => natMem s gd).flatMap fun s => condenseFrom n q trG acG q gd s
 rw [fL, flatMap_assoc, jL]; exact aH (flatMap · _) (funext fun s => by
  change (Nat.rec (motive := fun _ => List CIt) [inr ([], gd, s)] _ q).flatMap h3 = _
  simpa using go q [] gd s)
private theorem pNFAOrd : Primrec computeNFAOrdinal := by
 have hwp : Pr (fun x : ℕ × TL × Chain => chainToWP x.1 x.2.1 x.2.2) :=
  (pMap q22 (eE4 p2 (eH5.comp p2) (eG4.comp (eE1.comp (pp (cA q11) (pp (cD q11) q12)))))).of_eq
   fun ⟨_, _, P⟩ => jV fun a _ => by cases a <;> rfl
 have cD := eK7; have h0 := (eE9 []).comp (eH8.comp (pp p1 (pp q12 (pp (cA cD) (pRng.comp q12)))))
  (Primrec.pred.comp (eF1.comp p1))
 exact eL1.comp (eJ7.comp (pMap (cB cD) (pp (hwp.comp (pp q11 (pp (cA (cD.comp p1)) p2)))
   (eJ8.comp (pp q11 (pp (cA (cD.comp p1)) (pp (h0.comp p1) p2)))))))
private theorem pDFAToNFA : Primrec dfaToNFA := (pp p1 (pp q12 (pp (pFlat (pRng.comp q12)
      (pMap (pRng.comp q11) (pp q21 (pp p2 (pOpt (pLkp2.comp (pp q21 p2) (q12.comp (p2.comp q11)))
          q21 (pcd (pBlt.comp p2 (p1.comp (q21.comp q11))) p2 (p2.comp q11)))))))
    (pp (pSing.comp (q12.comp q22)) (pFilt (q22.comp q22)
        (pBlt.comp p2 (p1.comp q21))))))).of_eq fun ⟨n, q, tr, s₀, acc⟩ => by
    simp only [dfaToNFA]; refine congrArg (fun e => (n, q, e, [s₀], _))
      (List.flatMap_congr fun s _ => List.map_congr_left fun a _ => ?_)
    cases tr.lookup (s, a) with | none => rfl | some t => dsimp; cases Nat.blt t q <;> rfl
private theorem pEncCNF : Primrec encodeOrdCNF := by
 have h0 : Pr encodeNatONote := (pcd (pBeq.comp .id (pc 0)) (pc 0)
   (dW.comp (Primrec₂.natPair.comp (pc 0) (Primrec₂.natPair.comp .id (pc 0))))).of_eq
   fun d => by cases d <;> rfl
 have hep : Pr encodeExpPoly := (pFr .id (pc 0) (pcd (pBeq.comp (cB q12) (pc 0)) q22
   (dW.comp (Primrec₂.natPair.comp (h0.comp (cA q12))
    (Primrec₂.natPair.comp (cB q12) q22))))).of_eq fun p => by
   induction p with
   | nil => rfl
   | cons t ts ih =>
     rcases t with ⟨d, _ | c⟩
     · change ts.foldr _ 0 = encodeExpPoly ts; exact ih
     · exact aH (fun r => Nat.pair (encodeNatONote d) (Nat.pair (c + 1) r) + 1) ih
 exact (pFr .id (pc 0) (pcd (pBeq.comp (cB q12) (pc 0)) q22
  (dW.comp (Primrec₂.natPair.comp (hep.comp (cA q12))
   (Primrec₂.natPair.comp (cB q12) q22))))).of_eq fun c => by
  induction c with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨e, _ | k⟩
    · change ts.foldr _ 0 = encodeOrdCNF ts; exact ih
    · exact aH (fun r => Nat.pair (encodeExpPoly e) (Nat.pair (k + 1) r) + 1) ih

def computeNFAOrdinalCode (M : FinNFACode) : ℕ := encodeOrdCNF (computeNFAOrdinal M)

def computeDFAOrdinalCode (D : FinDFACode) : ℕ := encodeOrdCNF (computeDFAOrdinal D)
private abbrev rJ := computeDFAOrdinalCode

theorem primrec_computeNFAOrdinalCode : Primrec computeNFAOrdinalCode := pEncCNF.comp pNFAOrd

theorem primrec_computeDFAOrdinalCode : Primrec computeDFAOrdinalCode :=
 primrec_computeNFAOrdinalCode.comp pDFAToNFA

theorem computable_computeNFAOrdinalCode : Computable computeNFAOrdinalCode :=
 primrec_computeNFAOrdinalCode.to_comp

theorem computable_computeDFAOrdinalCode : Computable computeDFAOrdinalCode :=
 primrec_computeDFAOrdinalCode.to_comp

/-- Main Theorem (MathOverflow 237188): primitive recursive and computable DFA subword ordinal. -/
theorem mathoverflow_237188 :
    ∃ f : FinDFACode → ℕ, Primrec f ∧ Computable f ∧ ∀ M : FinDFACode, ∃ o : ONote,
        o.NF ∧ encodeONote o = f M ∧ subwordOrdinal (dfaLanguage M) = o.repr :=
  ⟨computeDFAOrdinalCode, primrec_computeDFAOrdinalCode, computable_computeDFAOrdinalCode, fun M =>
    let ⟨hn, he⟩ := subwordOrdinal_dfaLanguage_eq M
    let ⟨hr, hf⟩ := ordCNFToONote_repr_and_nf hn
    ⟨_, hf, (encodeOrdCNF_eq _).symm, he.trans hr.symm⟩⟩

theorem mathoverflow_237188_nfa :
    ∃ f : FinNFACode → ℕ, Primrec f ∧ Computable f ∧ ∀ M : FinNFACode, ∃ o : ONote,
        o.NF ∧ encodeONote o = f M ∧ subwordOrdinal (nfaLang M) = o.repr :=
  ⟨computeNFAOrdinalCode, primrec_computeNFAOrdinalCode, computable_computeNFAOrdinalCode, fun M =>
    let ⟨hn, he⟩ := subwordOrdinal_nfaLang_eq M
    let ⟨hr, hf⟩ := ordCNFToONote_repr_and_nf hn
    ⟨_, hf, (encodeOrdCNF_eq _).symm, he.trans hr.symm⟩⟩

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
          subwordOrdinal (dfaLanguage (monoidCodeToDFA C)) = o.repr := by
 have hga : Pr (fun y : (FinMonoidCode × ℕ) × ℕ => (y.1.1.2.2.2.2.1[y.2]?).getD y.1.1.2.2.2.1) :=
  (pOpt (eD1?.comp (cD (cF (cB q11))) p2)
   (cD (cF q11)) p2).of_eq fun ⟨⟨C, _⟩, a⟩ => by
    dsimp; cases C.2.2.2.2.1[a]? <;> rfl
 have h0 : Pr (fun y : (FinMonoidCode × ℕ) × ℕ =>
  ((y.1.2, y.2), match y.1.1.2.2.1.lookup (y.1.2, (y.1.1.2.2.2.2.1[y.2]?).getD y.1.1.2.2.2.1) with
   | some r => bif r.blt y.1.1.2.1 then r else y.1.2 | none => y.1.2)) :=
  (pp (pp q21 p2) (pOpt (pLkp2.comp (pp q21 hga) (cD (cB q11)))
    q21 (pcd (pBlt.comp p2 (cA (cE q11)))
     p2 (cB q11)))).of_eq fun ⟨⟨C, s⟩, a⟩ => by
      dsimp; cases C.2.2.1.lookup _ <;> rfl
 have hm : Pr monoidCodeToDFA := (pp p1 (pp q12 (pp (pFlat (pRng.comp q12)
   (pMap (pRng.comp q11) h0))
   (pp (cD q22)
    (cF (cB q22)))))).of_eq fun ⟨n, m, tbl, one, gen, acc⟩ => by
   refine aH (fun t => (n, m, t, one, acc))
    (lZ fun s _ => jV fun a _ => ?_)
   dsimp only; cases tbl.lookup _ with | none => rfl | some r => dsimp; cases r.blt m <;> rfl
 obtain ⟨f, _, hf, hs⟩ := mathoverflow_237188
 exact ⟨f ∘ monoidCodeToDFA, hf.comp hm.to_comp, fun C => hs (monoidCodeToDFA C)⟩
private theorem wC {q n : ℕ} (g : ℕ → ℕ → ℕ) {s a : ℕ} (hs : s < q) (ha : a < n) :
    ((range q).flatMap fun s' => (range n).map fun a' =>
      ((s', a'), g s' a')).lookup (s, a) = some (g s a) := by
 let rec hr : ∀ {xs : List ℕ}, xs.Nodup → a ∈ xs → (xs.map fun x =>
   ((s, x), g s x)).lookup (s, a) = some (g s a)
  | [], _, m => by cases m
  | x :: xs, d, m => by
    rcases mem_cons.mp m with rfl | m; · simp
    have nE : ((s, a) == (s, x)) = false :=
       beq_false_of_ne fun h =>
        (nodup_cons.mp d).1 ((Prod.mk.inj h).2.symm ▸ m); simp [lookup_cons, nE,
         hr (nodup_cons.mp d).2 m]
 have hn (s' : ℕ) (ne : s ≠ s') (xs : List ℕ) : (xs.map fun x =>
   ((s', x), g s' x)).lookup (s, a) = none := by induction xs with
     | nil => rfl
     | cons _ _ ih =>
      simp [lookup_cons,
                                                            beq_false_of_ne fun h =>
                                                             ne (Prod.mk.inj h).1, ih]
 let rec hf : ∀ {ys : List ℕ}, ys.Nodup → s ∈ ys → (ys.flatMap fun y => (range n).map fun x =>
   ((y, x), g y x)).lookup (s, a) = some (g s a)
  | [], _, m => by cases m
  | y :: ys, d, m => by
     rw [flatMap_cons, lookup_append]; rcases aE.mp m with rfl | m
     · rw [hr dQ (aM.mpr ha)]; rfl
     · rw [hn y fun e => (dM.mp d).1 (e ▸ m)]; exact hf (dM.mp d).2 m
 exact hf dQ (aM.mpr hs)

def encodeMathlibDFA {α σ : Type} (n q : ℕ) (eα : α ≃ Fin n) (eσ : σ ≃ Fin q)
    (M : DFA α σ) [DecidablePred (· ∈ M.accept)] : FinDFACode :=
  let tr := (List.range q).flatMap fun s =>
    (List.range n).map fun a =>
      ((s, a), if h : s < q ∧ a < n then
        (eσ (M.step (eσ.symm ⟨s, h.1⟩) (eα.symm ⟨a, h.2⟩))).1 else s)
  let acc := (List.range q).filter fun s =>
    if hs : s < q then if eσ.symm ⟨s, hs⟩ ∈ M.accept then true else false else false
  (n, q, tr, (eσ M.start).1, acc)
private abbrev rG := @encodeMathlibDFA
private theorem tB {A S : Type} {n q : ℕ} (eα : A ≃ Fin n) (eσ : S ≃ Fin q)
    (D : DFA A S) [DecidablePred (· ∈ D.accept)] (w : List ℕ) :
    w ∈ dfaLanguage (rG n q eα eσ D) ↔
      ∃ u : List A, u ∈ D.accepts ∧ u.map (fun a => (eα a).1) = w := by
 let E := rG n q eα eσ D
 let step (s a : ℕ) : ℕ := match E.2.2.1.lookup (s, a) with
  | some t => if t < q then t else s | none => s
 have hU : ∀ (u : List A) (s : S),
  (u.map fun a => (eα a).1).foldl step (eσ s).1 = (eσ (D.evalFrom s u)).1 := fun u => by
  induction u with
  | nil => exact fun _ => rfl
  | cons a us ih =>
    intro s; simp only [dZ, bU]; have sT : step (eσ s).1 (eα a).1 = (eσ (D.step s a)).1 := by
     dsimp only [step, E, rG, encodeMathlibDFA]; rw [wC _ (eσ s).2 (eα a).2]; dsimp only
     rw [dif_pos ⟨(eσ s).2, (eα a).2⟩, if_pos (eσ _).2]; simp
    rw [sT]; exact ih (D.step s a)
 have hA (s : S) : (eσ s).1 ∈ E.2.2.2.2 ↔ s ∈ D.accept := by
  simp [E, encodeMathlibDFA, mem_filter, List.mem_range, (eσ s).2]
 refine ⟨fun ⟨_, bD, ha⟩ => ?_, fun ⟨u, hu, he⟩ => ?_⟩
 · have hex : ∀ xs : List ℕ, (∀ a ∈ xs, a < n) → ∃ u : List A, u.map (fun a => (eα a).1) = xs :=
    fun xs => by
    induction xs with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons b ws iw => exact fun hb => let ⟨us, e⟩ := iw fun c m => hb c (aD _ m)
       ⟨eα.symm ⟨b, hb b mem_cons_self⟩ :: us, by simp [e, Equiv.apply_symm_apply]⟩
   obtain ⟨u, rfl⟩ := hex w bD
   exact ⟨u, (hA _).mp (by
     change (u.map fun a =>
      (eα a).1).foldl step (eσ D.start).1 ∈ E.2.2.2.2 at ha; rwa [hU] at ha), rfl⟩
 · subst he; refine ⟨(eσ D.start).2, fun _ h => by
     obtain ⟨a, _, rfl⟩ := aF.mp h; exact (eα a).2, ?_⟩
   change (u.map fun a => (eα a).1).foldl step (eσ D.start).1 ∈ E.2.2.2.2
   rw [hU]; exact (hA _).mpr hu

theorem subwordOrdinal_mathlib_DFA {α σ : Type} {n q : ℕ} (eα : α ≃ Fin n) (eσ : σ ≃ Fin q)
    (D : DFA α σ) [DecidablePred (· ∈ D.accept)] :
    subwordOrdinal (D.accepts : Set (List α)) =
      evalOrdCNF (computeDFAOrdinal (encodeMathlibDFA n q eα eσ D)) := by
 have : Finite α := Finite.of_equiv _ eα.symm
 let E := rG n q eα eσ D
 rw [← (sDF E).2,
  oG (n := n) fun _ h => h.2.1]
 exact (kV (Equiv.ofBijective (fun w : { x : List α // x ∈ (D.accepts : Set (List α)) } =>
  (⟨w.1.map eα, (tB eα eσ D _).mpr ⟨w.1, w.2, by simp [List.map_map,
    Function.comp_def]⟩⟩ : { x : List (Fin n) // x ∈ toFinLang n (dfaLanguage E) }))
  ⟨fun a b h => bQ (dU.mpr eα.injective (aH Subtype.val h)),
   fun ⟨v, hv⟩ => by
    obtain ⟨u, hu, he⟩ := (tB eα eσ D _).mp hv
    exact ⟨⟨u, hu⟩, Subtype.ext (map_injective_iff.mpr Fin.val_injective (by
      simpa [Function.comp_def] using he))⟩⟩)
  fun a b => ⟨fun h => h.map eα, fun h => by
   obtain ⟨z, hz, he⟩ := iZ.mp h; rwa [show z = a.1 from dU.mpr eα.injective he.symm] at hz⟩)

theorem subwordOrdinal_mathlib_NFA {α σ : Type} {n q : ℕ} (eα : α ≃ Fin n)
    (eσ : Set σ ≃ Fin q) (M : NFA α σ) [DecidablePred (· ∈ M.toDFA.accept)] :
    subwordOrdinal (M.accepts : Set (List α)) =
      evalOrdCNF (computeDFAOrdinal (encodeMathlibDFA n q eα eσ M.toDFA)) := by
 rw [← NFA.toDFA_correct]; exact subwordOrdinal_mathlib_DFA eα eσ M.toDFA

theorem subwordOrdinal_mathlib_monoid {α M : Type} [Monoid M] {n m : ℕ}
    (eα : α ≃ Fin n) (eM : M ≃ Fin m) (g : α → M) (S : Set M) [DecidablePred (· ∈ S)] :
    subwordOrdinal { w : List α | (w.map g).prod ∈ S } =
      evalOrdCNF (computeDFAOrdinal
        (encodeMathlibDFA n m eα eM ⟨fun s a => s * g a, 1, S⟩)) := by
 have eQ : ({ w : List α | (w.map g).prod ∈ S } : Set (List α)) =
  (⟨fun s a => s * g a, 1, S⟩ : DFA α M).accepts := by
  ext w
  have hf : ∀ (u : List α) (s : M), u.foldl (fun t a => t * g a) s = s * (u.map g).prod := by
   intro u; induction u with
   | nil => intro s; simp
   | cons a us ih => intro s; simp [ih, mul_assoc]
  change (w.map g).prod ∈ S ↔ w.foldl (fun s a => s * g a) 1 ∈ S
  rw [hf, one_mul]
 rw [eQ]; exact subwordOrdinal_mathlib_DFA eα eM _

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
private abbrev oS := @regexNFAState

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
private abbrev oQ := @regexToMathlibNFA
private theorem tS {A : Type} (P : RE A) :
    (oQ P).accepts = P.matches' := by
 have st {σ} (M : NFA A σ) S w : ∀ r, r ∈ M.evalFrom S w ↔ ∃ s ∈ S, r ∈ M.evalFrom {s} w := by
  induction w generalizing S with
  | nil => exact fun r => ⟨(⟨r, ·, rfl⟩), fun ⟨_, h, e⟩ => e ▸ h⟩
  | cons a w ih =>
    refine fun r => (ih _ r).trans ?_
    simp only [NFA.stepSet, mem_iUnion, exists_prop, NFA.evalFrom, bU] at ih ⊢
    exact ⟨fun ⟨y, ⟨s, hs, hy⟩, hr⟩ => ⟨s, hs, (ih _ r).mpr ⟨y, by simpa using hy, hr⟩⟩,
     fun ⟨s, hs, hr⟩ => let ⟨y, hy, hr'⟩ := (ih _ r).mp hr; ⟨y, ⟨s, hs, by simpa using hy⟩, hr'⟩⟩
 have hc {σ} (M : NFA A σ) s a u r :
  r ∈ M.evalFrom {s} (a :: u) ↔ ∃ s' ∈ M.step s a, r ∈ M.evalFrom {s'} u := by
  change r ∈ M.evalFrom (M.stepSet {s} a) u ↔ _; rw [st]; simp [NFA.stepSet]
 have hm {σ} (M : NFA A σ) w : w ∈ M.accepts ↔ ∃ s ∈ M.start, ∃ r ∈ M.accept,
   r ∈ M.evalFrom {s} w :=
  ⟨fun ⟨r, hr, h⟩ => let ⟨s, hs, h'⟩ := (st M _ w r).mp h; ⟨s, hs, r, hr, h'⟩,
   fun ⟨s, hs, r, hr, h⟩ => ⟨r, hr, (st M _ w r).mpr ⟨s, hs, h⟩⟩⟩
 have hom {σ T} (M : NFA A σ) (N : NFA A T) (f : σ → T)
  (hf : ∀ s a x, x ∈ N.step (f s) a ↔ x ∈ f '' M.step s a) (u : List A) :
  ∀ s x, x ∈ N.evalFrom {f s} u ↔ x ∈ f '' M.evalFrom {s} u := by
  induction u with
  | nil => exact fun s x => ⟨(⟨s, rfl, ·.symm⟩), fun ⟨_, e1, e2⟩ => e2.symm.trans (aH f e1)⟩
  | cons a u ih =>
    exact fun s x => (hc N _ a u x).trans
     ⟨fun ⟨_, h, hx⟩ => let ⟨t, h1, e⟩ := (hf s a _).mp h
      let ⟨r, h', ex⟩ := (ih t x).mp (e ▸ hx); ⟨r, (hc M s a u r).mpr ⟨t, h1, h'⟩, ex⟩,
     fun ⟨r, hr, ex⟩ => let ⟨t, h1, h'⟩ := (hc M s a u r).mp hr
      ⟨f t, (hf s a _).mpr ⟨t, h1, rfl⟩, (ih t x).mpr ⟨r, h', ex⟩⟩⟩
 induction P with
 | zero => exact cZ fun w => (hm _ w).trans ⟨fun ⟨s, _⟩ => s.elim, False.elim⟩
 | epsilon =>
   ext w; rw [hm]; change _ ↔ w = []; cases w with
   | nil => exact ⟨fun _ => rfl, fun _ => ⟨(), trivial, (), trivial, rfl⟩⟩
   | cons a u => exact ⟨fun ⟨_, _, _, _, h⟩ => let ⟨_, h, _⟩ := (hc _ _ a u _).mp h;
                                               h.elim, by simp⟩
 | char c =>
   ext w; rw [hm]; change _ ↔ w = [c]; rcases w with _ | ⟨a, _ | ⟨b, v⟩⟩
   · exact ⟨fun ⟨_, h0, _, h1, h2⟩ => Bool.noConfusion (h0.symm.trans (h2.symm.trans h1)), by simp⟩
   · exact ⟨fun ⟨s, _, r, _, h⟩ => by obtain ⟨_, ⟨_, rfl, _⟩, _⟩ := (hc _ s a [] r).mp h; rfl,
      fun h =>
        ⟨false, rfl, true, rfl, (hc _ _ a [] _).mpr ⟨true, ⟨rfl, singleton_inj.mp h, rfl⟩, rfl⟩⟩⟩
   · exact ⟨fun ⟨s, _, r, _, h⟩ => by
      obtain ⟨_, ⟨_, _, rfl⟩, h2⟩ := (hc _ s a _ r).mp h
      obtain ⟨_, ⟨h3, _⟩, _⟩ := (hc _ true b v r).mp h2; exact Bool.noConfusion h3, by simp⟩
 | plus P Q iP iQ =>
   have hl := hom (oQ P) (oQ (P.plus Q)) .inl fun _ _ _ => Iff.rfl
   have hr := hom (oQ Q) (oQ (P.plus Q)) .inr fun _ _ _ => Iff.rfl
   ext w; change _ ↔ w ∈ P.matches' ∨ w ∈ Q.matches'; simp only [← iP, ← iQ, hm]
   exact ⟨fun ⟨_, h0, r, ha, hv⟩ => h0.imp
    (fun ⟨p, hp, e⟩ => let ⟨p', h', er⟩ := (hl w p r).mp (e ▸ hv)
     ⟨p, hp, p', by rcases er ▸ ha with ⟨_, h, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩; exact h, h'⟩)
    fun ⟨q, hq, e⟩ => let ⟨q', h', er⟩ := (hr w q r).mp (e ▸ hv)
     ⟨q, hq, q', by rcases er ▸ ha with ⟨_, _, ⟨⟩⟩ | ⟨_, h, ⟨⟩⟩; exact h, h'⟩,
    (·.elim (fun ⟨p, hp, p', ha, hv⟩ =>
      ⟨_, .inl ⟨p, hp, rfl⟩, _, .inl ⟨p', ha, rfl⟩, (hl w p _).mpr ⟨p', hv, rfl⟩⟩)
     fun ⟨q, hq, q', ha, hv⟩ =>
       ⟨_, .inr ⟨q, hq, rfl⟩, _, .inr ⟨q', ha, rfl⟩, (hr w q _).mpr ⟨q', hv, rfl⟩⟩)⟩
 | comp P Q iP iQ =>
   let M1 := oQ P; let M2 := oQ Q; let MC := oQ (P.comp Q)
   have hr := hom M2 MC .inr fun _ _ _ => Iff.rfl
   have hl (u : List A) : ∀ p x, x ∈ MC.evalFrom {.inl p} u ↔ x ∈ .inl '' M1.evalFrom {p} u ∨
    ∃ u1 a u2, u = u1 ++ a :: u2 ∧ (∃ p' ∈ M1.accept, p' ∈ M1.evalFrom {p} u1) ∧
     ∃ q0 ∈ M2.start, x ∈ .inr '' M2.evalFrom {q0} (a :: u2) := by
    induction u with
    | nil => exact fun p x => ⟨(.inl ⟨p, rfl, ·.symm⟩), (·.elim (fun ⟨_, a, b⟩ =>
       b.symm.trans (aH Sum.inl a))
       fun ⟨u1, _, _, e, _⟩ => by cases u1 <;> cases e)⟩
    | cons b u ih =>
      exact fun p x => (hc MC _ b u x).trans
       ⟨fun ⟨_, hs, hx⟩ => hs.elim
        (fun ⟨t, h1, e⟩ => ((ih t x).mp (e ▸ hx)).imp (fun ⟨p', h', ex⟩ =>
          ⟨p', (hc M1 p b u p').mpr ⟨t, h1, h'⟩, ex⟩)
         fun ⟨u1, a, u2, eu, ⟨p', ha, h'⟩, r⟩ =>
           ⟨b :: u1, a, u2, eu ▸ rfl, ⟨p', ha, (hc M1 p b u1 p').mpr ⟨t, h1, h'⟩⟩, r⟩)
        fun ⟨ha, q0, h0, t, h1, e⟩ => let ⟨q', h', ex⟩ := (hr u t x).mp (e ▸ hx)
         .inr ⟨[], b, u, rfl, ⟨p, ha, rfl⟩, q0, h0, q', (hc M2 q0 b u q').mpr ⟨t, h1, h'⟩, ex⟩,
        (·.elim (fun ⟨p', h', ex⟩ => let ⟨t, h1, h'⟩ := (hc M1 p b u p').mp h'
         ⟨_, .inl ⟨t, h1, rfl⟩, (ih t x).mpr (.inl ⟨p', h', ex⟩)⟩)
         fun ⟨u1, a, u2, eu, ⟨p', ha, h'⟩, q0, h0, q', hq, ex⟩ => by
          cases u1 <;> cases eu
          · cases h'; obtain ⟨t, h1, hq⟩ := (hc M2 q0 b u q').mp hq
            exact ⟨_, .inr ⟨ha, q0, h0, t, h1, rfl⟩, (hr u t x).mpr ⟨q', hq, ex⟩⟩
          · obtain ⟨t, h1, h'⟩ := (hc M1 p b _ p').mp h'
            exact ⟨_, .inl ⟨t, h1, rfl⟩, (ih t x).mpr (.inr ⟨_, a, u2, rfl, ⟨p', ha, h'⟩, q0, h0,
              q', hq, ex⟩)⟩)⟩
   ext w; change _ ↔ w ∈ P.matches' * Q.matches'; rw [Language.mem_mul, ← iP, ← iQ, hm]
   refine ⟨fun ⟨_, ⟨p, hp, e⟩, r, ha, hv⟩ => ?_, fun ⟨u1, h1, u2, h2, e⟩ => ?_⟩
   · rcases (hl w p r).mp (e ▸ hv) with ⟨p', h', rfl⟩ | ⟨u1, a, u2, rfl, ⟨p', pa, h'⟩, q0, h0, q',
                                                        hq, rfl⟩
     · rcases ha with ⟨_, _, ⟨⟩⟩ | ⟨⟨q0, h0, qa⟩, _, pa, ⟨⟩⟩
       exact ⟨w, (hm M1 w).mpr ⟨p, hp, p', pa, h'⟩, [], (hm M2 []).mpr ⟨q0, h0, q0, qa, rfl⟩,
         w.append_nil⟩
     · rcases ha with ⟨_, qa, ⟨⟩⟩ | ⟨_, _, _, ⟨⟩⟩
       exact ⟨u1, (hm M1 u1).mpr ⟨p, hp, p', pa, h'⟩, _, (hm M2 _).mpr ⟨q0, h0, q', qa, hq⟩, rfl⟩
   · subst e; obtain ⟨p, hp, p', pa, hp'⟩ := (hm M1 u1).mp h1; obtain ⟨q0, h0, q', qa, hq⟩ :=
      (hm M2 u2).mp h2
     cases u2 with
     | nil => cases hq; exact ⟨_, ⟨p, hp, rfl⟩, _, .inr ⟨⟨q0, h0, qa⟩, p', pa, rfl⟩,
        (hl _ p _).mpr (.inl ⟨p', by rwa [jJ], rfl⟩)⟩
     | cons a u2 => exact ⟨_, ⟨p, hp, rfl⟩, _, .inl ⟨q', qa, rfl⟩,
        (hl _ p _).mpr (.inr ⟨u1, a, u2, rfl, ⟨p', pa, hp'⟩, q0, h0, q', hq, rfl⟩)⟩
 | star P iP =>
   let M := oQ P; let MS := oQ P.star
   have lf (u : List A) : ∀ p p', p' ∈ M.evalFrom {p} u → some p' ∈ MS.evalFrom {some p} u := by
    induction u with
    | nil => exact fun _ _ => aH some
    | cons a u ih => exact fun p p' h => let ⟨t, h1, h⟩ := (hc M p a u p').mp h
       (hc MS _ a u _).mpr ⟨_, .inl ⟨t, h1, rfl⟩, ih t p' h⟩
   have ks {a u1 p0 t p' u2} (h0 : p0 ∈ M.start) (h1 : t ∈ M.step p0 a) (ha : p' ∈ M.accept)
    (hp : p' ∈ M.evalFrom {t} u1) (hk : u2 ∈ KStar.kstar (M.accepts : Language A)) :
    a :: u1 ++ u2 ∈ KStar.kstar (M.accepts : Language A) :=
    let ⟨L, e, hL⟩ := Language.mem_kstar_iff_exists_nonempty.mp hk
    Language.mem_kstar_iff_exists_nonempty.mpr ⟨(a :: u1) :: L, e ▸ rfl,
     forall_mem_cons.mpr ⟨⟨(hm M _).mpr ⟨_, h0, _, ha, (hc M _ a u1 _).mpr ⟨_, h1, hp⟩⟩, by simp⟩,
       hL⟩⟩
   have dc (u : List A) : ∀ p r, r ∈ M.accept → some r ∈ MS.evalFrom {some p} u →
    ∃ u1 u2, u = u1 ++ u2 ∧ (∃ p' ∈ M.accept, p' ∈ M.evalFrom {p} u1) ∧
     u2 ∈ KStar.kstar (M.accepts : Language A) := by
    induction u with
    | nil => exact fun _ r hr h => ⟨[], [], rfl, ⟨r, hr, Option.some.inj h ▸ rfl⟩, ⟨[], rfl, by
       simp⟩⟩
    | cons a u ih =>
      intro p r hr h; rcases (hc MS _ a u _).mp h with ⟨_, ⟨t, h1, rfl⟩ | ⟨ha, p0, h0, t, h1, rfl⟩,
        hx⟩
      · obtain ⟨u1, u2, rfl, ⟨p', ha, h'⟩, hk⟩ := ih t r hr hx
        exact ⟨a :: u1, u2, rfl, ⟨p', ha, (hc M p a u1 p').mpr ⟨t, h1, h'⟩⟩, hk⟩
      · obtain ⟨u1, u2, rfl, ⟨p', ha', h'⟩, hk⟩ := ih t r hr hx
        exact ⟨[], _, rfl, ⟨p, ha, rfl⟩, ks h0 h1 ha' h' hk⟩
   ext w; change _ ↔ w ∈ KStar.kstar P.matches'; rw [← iP, hm]; refine ⟨?_, fun hk => ?_⟩
   · rintro ⟨_, rfl, r, hr, hv⟩; cases w with
     | nil => exact ⟨[], rfl, by simp⟩
     | cons a u =>
       obtain ⟨_, ⟨p0, h0, t, h1, rfl⟩, hx⟩ := (hc MS none a u r).mp hv
       rcases hr with rfl | ⟨r', ha, rfl⟩
       · have no (v : List A) : ∀ q, none ∉ MS.evalFrom {some q} v := by
          induction v with
          | nil => intro _ h; cases h
          | cons b v ih =>
            intro q h; rcases (hc MS _ b v _).mp h with ⟨_, ⟨t, _, rfl⟩ | ⟨_, _, _, t, _, rfl⟩,
              h⟩ <;> exact ih t h
         exact (no u t hx).elim
       · obtain ⟨u1, u2, rfl, ⟨p', ha', h'⟩, hk⟩ := dc u t r' ha hx; exact ks h0 h1 ha' h' hk
   · obtain ⟨L, rfl, hL⟩ := Language.mem_kstar_iff_exists_nonempty.mp hk; clear hk
     induction L with
     | nil => exact ⟨none, rfl, none, .inl rfl, rfl⟩
     | cons v L ih =>
       obtain ⟨⟨hv, ne⟩, hL'⟩ := forall_mem_cons.mp hL
       cases v with | nil => exact (ne rfl).elim | cons a u =>
       obtain ⟨p0, h0, p', ha, hp⟩ := (hm M _).mp hv; obtain ⟨t, h1, hp⟩ := (hc M p0 a u p').mp hp
       have v1 : some p' ∈ MS.evalFrom {none} (a :: u) :=
         (hc MS none a u _).mpr ⟨_, ⟨p0, h0, t, h1, rfl⟩, lf u t p' hp⟩
       obtain ⟨_, rfl, r, hr, rt⟩ := ih hL'; rw [flatten_cons]; cases hf : L.flatten with
       | nil => exact ⟨none, rfl, _, .inr ⟨p', ha, rfl⟩, by rwa [append_nil]⟩
       | cons b rs =>
         obtain ⟨_, ⟨q0, hq0, q1, hq1, rfl⟩, rt⟩ := (hc MS none b rs r).mp (hf ▸ rt)
         refine ⟨none, rfl, r, hr, ?_⟩; change r ∈ MS.evalFrom {none} ((a :: u) ++ (b :: rs))
         rw [NFA.evalFrom_append]
         exact (st MS _ _ r).mpr ⟨_, v1, (hc MS _ b rs r).mpr ⟨_, .inr ⟨ha, q0, hq0, q1, hq1, rfl⟩,
           rt⟩⟩

theorem subwordOrdinal_mathlib_regex {α : Type} {n q : ℕ} (eα : α ≃ Fin n)
    (P : RegularExpression α) (eσ : Set (regexNFAState P) ≃ Fin q)
    [DecidablePred (· ∈ (regexToMathlibNFA P).toDFA.accept)] :
    let D := encodeMathlibDFA n q eα eσ (regexToMathlibNFA P).toDFA
    subwordOrdinal (P.matches' : Set (List α)) = evalOrdCNF (computeDFAOrdinal D) ∧
    ∃ o : ONote, o.NF ∧ encodeONote o = computeDFAOrdinalCode D ∧
      subwordOrdinal (P.matches' : Set (List α)) = o.repr := by
 intro D; have h1 : subwordOrdinal (P.matches' : Set (List α)) = evalOrdCNF (rH D) := by
  rw [← tS P]; exact subwordOrdinal_mathlib_NFA eα eσ _
 obtain ⟨hN, _⟩ := sDF D
 exact ⟨h1, ordCNFToONote (rH D), (oNF hN).2, (encodeOrdCNF_eq _).symm, h1.trans (oNF hN).1.symm⟩
private theorem sD {A : Type} : ∀ R : RE A, Finite (oS R)
  | 0 => inferInstanceAs (Finite PEmpty)
  | 1 => inferInstanceAs (Finite PUnit)
  | .char _ => inferInstanceAs (Finite Bool)
  | .plus P Q => by have := sD P; have := sD Q; exact inferInstanceAs (Finite (_ ⊕ _))
  | .comp P Q => by have := sD P; have := sD Q; exact inferInstanceAs (Finite (_ ⊕ _))
  | .star P => by have := sD P; exact inferInstanceAs (Finite (Option _))
private theorem qX {A : Type} (R : RE A) :
    ∃ (S : Type) (_ : Fintype S) (D : DFA A S), (D.accepts : Set (List A)) = R.matches' := by
 have := sD R; let _ : Fintype (Set (oS R)) := Fintype.ofFinite _
 exact ⟨Set (oS R), inferInstance, (oQ R).toDFA,
  by rw [NFA.toDFA_correct, tS]⟩
private def vQ {A : Type} : List A → RE A
  | [] => 1
  | a :: w => .char a * vQ w
private theorem uW {A : Type} : ∀ w : List A, (vQ w).matches' = ({w} : Set (List A))
  | [] => matches'_epsilon
  | a :: w => by
    simp only [vQ, matches'_mul, matches'_char, uW w]; ext u; constructor
    · rintro ⟨_, rfl, _, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨[a], rfl, w, rfl, rfl⟩
private def uC {A : Type} : List (RE A) → RE A
  | [] => 0
  | r :: rs => r + uC rs
private theorem xP {A : Type} : ∀ (rs : List (RE A)) w,
    w ∈ (uC rs).matches' ↔ ∃ r ∈ rs, w ∈ r.matches'
  | [], _ => by simp [uC]
  | r :: rs, w => by
    change w ∈ r.matches' ∨ w ∈ (uC rs).matches' ↔ _; rw [xP rs]; simp
private def tF {A : Type} (xs : List A) : RE A :=
  (uC (xs.map .char)).star
private theorem xF {A : Type} (xs : List A) (w : List A) :
    w ∈ (tF xs).matches' ↔ ∀ a ∈ w, a ∈ xs := by
 simp only [tF, matches'_star, Language.mem_kstar, xP, aF]; refine ⟨fun ⟨L, h, hL⟩ => by
  subst h; intro a ha; obtain ⟨y, hy, hay⟩ := mem_flatten.mp ha
  obtain ⟨_, ⟨c, hc, rfl⟩, hyc⟩ := hL y hy; exact (bC.mp ((cX.mp hyc) ▸ hay)) ▸ hc,
  fun hw => ⟨w.map (· :: []), by clear hw; induction w with
    | nil => rfl
    | cons a ws ih => exact aH (a :: ·) ih,
   fun y hy => by
    obtain ⟨c, hc, rfl⟩ := aF.mp hy; exact ⟨.char c, ⟨c, hw c hc, rfl⟩, rfl⟩⟩⟩
private theorem uE {A B : Type} [Finite A] [Finite B]
    {L1 : Set (List A)} {L2 : Set (List B)} (f : List A → List B)
    (hf : ∀ w ∈ L1, f w ∈ L2) (aN : ∀ {y x : List A}, f y <+ f x → y <+ x) :
    subwordOrdinal L1 ≤ subwordOrdinal L2 := by
 obtain ⟨r, hw, he, ht⟩ := oK L1; have := hw
 exact ht ▸ eT r (fun u => ⟨f u.1, hf u.1 u.2⟩)
  fun x y h0 hs => asymm h0 (he y x (aN hs) fun e => irrefl x (e ▸ h0))
private theorem eD5 {A : Type} [Finite A] {B : Set (List A)} {G : Ordinal.{0}}
    (hγ : 0 < G) (hB : subwordOrdinal B ≤ ω ^ G) : subwordOrdinal ({[]} ∪ B) ≤ ω ^ G :=
  gD fun x hx => hx.elim
    (fun e => by
      subst e; rw [show oY ({[]} ∪ B) [] = ∅ by ext w; simp [oY, notAbove], subwordOrdinal_empty]
      exact bY _ bH)
    fun hxB => ((oE (L₂ := {[]} ∪ oY B x) fun w h =>
        h.1.imp id fun hb => (⟨hb, h.2⟩ : w ∈ oY B x)).trans (oF _ _)).trans_lt
      (eD (by
        rw [oH, ← opow_zero ω]; exact (cG aX).mpr hγ)
        ((kW hxB).trans_le hB))
private theorem qH {A : Type} :
    ∀ (p u z : List A), u <+ p ++ z → u.drop p.length <+ z
  | [], _, _, h => h
  | _ :: ps, [], _, _ => fF _
  | _ :: ps, u :: us, z, h => by
    cases h with
    | cons _ h' =>
      let rec hd : ∀ (l : List A) (a : A) (xs : List A), xs.drop l.length <+ (a :: xs).drop l.length
       | [], a, xs => jM a xs
       | _ :: l, _, [] => fF _
       | _ :: l, _, b :: xs => hd l b xs
      exact (hd ps u us).trans (qH ps (u :: us) z h')
    | cons_cons _ h' => exact qH ps us z h'
private theorem yX {A : Type} {R : ℕ} {y x P S : List A} (pS : P.length + S.length < R)
    (h : (y.map (aR R)).flatten <+ P ++ (x.map (aR R)).flatten ++ S) : y <+ x := by
 suffices go : ∀ (y x S : List A) d, d + S.length < R →
  (y.map (aR R)).flatten.drop d <+ (x.map (aR R)).flatten ++ S → y <+ x from
  go y x S P.length pS (qH P _ _ (aJ P .. ▸ h))
 intro y; induction y with
 | nil => simp
 | cons a ys iy => intro x; induction x with
   | nil => intro S d hd h; have := h.length_le; simp at this; omega
   | cons b xs ix =>
     intro S d hd h; simp only [dZ, flatten_cons, drop_append, drop_replicate,
      show d - (replicate R a).length = 0 by simp; omega, drop_zero, append_assoc] at h
     by_cases e : a = b
     · subst e; refine (iy xs S d hd ?_).cons_cons a
       rw [show aR R a = aR (R - d) a ++ aR d a by rw [← replicate_add]; congr 1; omega,
        aJ] at h
       simpa using qH (replicate d a) _ _ ((append_sublist_append_left _).mp h)
     · refine .cons b (ix S d hd ?_); simp only [dZ, flatten_cons, drop_append, drop_replicate,
        show d - (replicate R a).length = 0 by simp; omega, drop_zero]
       let rec sk : ∀ k {z}, aR (R - d) a ++ (ys.map (aR R)).flatten <+ aR k b ++ z →
        aR (R - d) a ++ (ys.map (aR R)).flatten <+ z
        | 0, _, s => s
        | k + 1, z, s => by
          obtain ⟨m, hm⟩ : ∃ m, R - d = m + 1 := ⟨R - d - 1, by omega⟩
          dsimp only [aR] at s; rw [hm, replicate_succ, replicate_succ, iE, iE] at s
          cases s with | cons _ s' => exact sk k (by simpa [hm, replicate_succ] using s')
                       | cons_cons => cases e rfl
       exact sk R h
private theorem zH (a b : ℕ) :
    ordNAdd (a : Ordinal.{0}) (b : Ordinal.{0}) = ((a + b : ℕ) : Ordinal.{0}) := by
 simpa using qF 0 a b
private theorem xV {A : Type} [BEq A] [LawfulBEq A] {xs : List A} (nD : xs.Nodup)
    {a : A} (ha : a ∈ xs) : (xs.filter (· != a)).length = xs.length - 1 := by
 obtain ⟨l, r, rfl⟩ := append_of_mem ha; obtain ⟨h1, h2⟩ := dM.mp (nodup_middle.mp nD)
 have f1 : l.filter (· != a) = l := lJ.mpr fun x m =>
  bne_iff_ne.mpr fun e => h1 (e ▸ jG _ m)
 have f2 : r.filter (· != a) = r := lJ.mpr fun x m =>
  bne_iff_ne.mpr fun e => h1 (e ▸ iV _ m)
 simp [f1, f2]
private theorem yQ {A : Type} (P Q : RE A) (w : List A) :
    w ∈ (P * Q).matches' ↔ ∃ u ∈ P.matches', ∃ v ∈ Q.matches', u ++ v = w := Iff.rfl
private theorem yK {A : Type} {r : A → A → Prop} (h : IsWellOrder A r) (a : A) :
    ¬ r a a := by have := h; exact irrefl a
private theorem zN {A : Type} {r : A → A → Prop} (h : IsWellOrder A r) {a b : A} :
    r a b → ¬ r b a := by have := h; exact asymm
private theorem eD8 {A : Type} {a : A} :
    ∀ {i j : ℕ}, i ≤ j → aR i a <+ aR j a
  | 0, _, _ => fF _
  | _ + 1, _ + 1, h => .cons_cons a (eD8 (Nat.le_of_succ_le_succ h))
private theorem tZ {A : Type} {c : A} :
    ∀ {u1 u2 v1 v2 : List A}, c ∉ u2 → u1 ++ c :: v1 <+ u2 ++ c :: v2 → v1 <+ v2
  | u1, [], v1, v2, _, h => by
    have h1 := ((dF u1 _).trans h)
    cases h1 with
    | cons _ h' => exact (jM c v1).trans h'
    | cons_cons _ h' => exact h'
  | [], _ :: u2, v1, v2, hu2, h => by
    cases h with
    | cons _ h' => exact tZ (u1 := []) (fun m => hu2 (aD _ m)) h'
    | cons_cons _ => exact (hu2 aC).elim
  | _ :: u1, _ :: u2, v1, v2, hu2, h => by
    cases h with
    | cons _ h' => exact tZ (fun m => hu2 (aD _ m)) h'
    | cons_cons _ h' => exact tZ (fun m => hu2 (aD _ m)) h'
private theorem vV {α : Type} [Finite α] {L A B : Set (List α)} (c : α)
    (hA : ∀ u ∈ A, c ∉ u) (hS : ∀ u ∈ A, ∀ v ∈ B, u ++ c :: v ∈ L) :
    subwordOrdinal A * subwordOrdinal B ≤ subwordOrdinal L := by
 obtain ⟨rA, woA, heA, htA⟩ := oK A; obtain ⟨rB, woB, heB, htB⟩ := oK B; have := woA; have := woB
 have h := eT (Prod.Lex rB rA)
  (fun p : B × A => ⟨p.2.1 ++ c :: p.1.1, hS p.2.1 p.2.2 p.1.1 p.1.2⟩)
  fun ⟨b1, a1⟩ ⟨b2, a2⟩ lT hs => by
   cases lT with
   | left _ _ hb => exact asymm hb (heB b2 b1 (tZ (hA a1.1 a1.2) hs) fun e => irrefl b1 (e ▸ hb))
   | right _ ha => exact asymm ha (heA a2 a1 ((asr _).mp hs) fun e => irrefl a1 (e ▸ ha))
 simpa [type_prod_lex, htA, htB] using h
private theorem xW {α : Type} [Finite α] (c : α) {A B : Set (List α)}
    {a b : Ordinal.{0}} (hA : subwordOrdinal A ≤ ω ^ a) (hB : subwordOrdinal B ≤ ω ^ b) :
    subwordOrdinal { w | ∃ u ∈ A, ∃ v ∈ B, u ++ c :: v = w } ≤ ω ^ ordNAdd a b := by
 have h1 : subwordOrdinal (oX {[c]} B) ≤ ω ^ b := by
  simpa only [kG] using subwordOrdinal_langAppend_le_omega0_opow (a := 0)
   (by rw [oH, opow_zero]) hB
 refine (oE fun w hw => by
  obtain ⟨u, hu, v, hv, rfl⟩ := hw
  exact ⟨u, hu, c :: v, ⟨[c], rfl, v, hv, rfl⟩, rfl⟩).trans
   (sLA hA h1)
private theorem uV {α : Type} [Finite α] [DecidableEq α] (c : α) (m : ℕ)
    {A B L : Set (List α)} (hAL : A ⊆ L) (hBL : B ⊆ L)
    (hA : ∀ u ∈ A, u.count c < m) (hB : ∀ v ∈ B, m ≤ v.count c) :
    subwordOrdinal A + subwordOrdinal B ≤ subwordOrdinal L := by
 obtain ⟨rA, woA, hrA, htA⟩ := oK A; obtain ⟨rB, woB, hrB, htB⟩ := oK B; have := woA; have := woB
 have h := eT (Sum.Lex rA rB)
  (fun s : A ⊕ₗ B => Sum.casesOn (ofLex s) (fun u => ⟨u.1, hAL u.2⟩) (fun v => ⟨v.1, hBL v.2⟩))
  fun x y hxy hs => by
   cases hxy with
   | inl h1 => exact zN woA h1 (hrA _ _ hs fun e => yK woA _ (e ▸ h1))
   | inr h2 => exact zN woB h2 (hrB _ _ hs fun e => yK woB _ (e ▸ h2))
   | sep a b => exact bJ ((hB _ b.2).trans (hs.count_le c)) (hA _ a.2)
 rwa [type_sum_lex, htA, htB] at h
private theorem tY {n : ℕ} {S : List (Fin n)} (nD : S.Nodup) (nE : S ≠ []) :
    subwordOrdinal { w : List (Fin n) | ∀ a ∈ w, a ∈ S } =
      ω ^ (ω ^ ((S.length - 1 : ℕ) : Ordinal.{0})) := by
 have hnd' : (S.map Fin.val).Nodup := nD.map iG
 have h1 := subwordOrdinal_wordsOver hnd' (by simpa using nE); rw [length_map] at h1
 have bD : ∀ w ∈ wordsOver (S.map Fin.val), ∀ a ∈ w, a < n := fun _ hw _ ha => by
  obtain ⟨x, _, rfl⟩ := aF.mp (hw _ ha); exact x.2
 rw [← h1, oG (n := n) bD]; exact kV ⟨fun ⟨w, hw⟩ => ⟨w, by
  change w.map Fin.val ∈ wordsOver (S.map Fin.val); intro _ hm
  obtain ⟨a, ha, rfl⟩ := aF.mp hm; exact cU (hw a ha)⟩, fun ⟨w, hw⟩ => ⟨w, fun a ha => by
  obtain ⟨x, hx, e⟩ := aF.mp (hw a.1 (cU ha)); exact Fin.ext e ▸ hx⟩, fun _ => rfl, fun _ => rfl⟩
  fun _ _ => Iff.rfl
private theorem tP {α : Type} [Finite α] (A : Set (List α)) (t : List α) :
    subwordOrdinal { w | ∃ u ∈ A, u ++ t = w } = subwordOrdinal A :=
  let B : Set (List α) := { w | ∃ u ∈ A, u ++ t = w }
  (kV (L1 := A) (L2 := B)
    { toFun := fun u => ⟨u.1 ++ t, u.1, u.2, rfl⟩
      invFun := fun w => ⟨w.1.take (w.1.length - t.length), by
        obtain ⟨u, hu, hw⟩ := w.2; rw [← hw]; simpa using hu⟩
      left_inv := fun u => Subtype.ext (by simp)
      right_inv := fun w => bQ (by
        obtain ⟨u, _, hw⟩ := w.2; dsimp only; rw [← hw, cQ, asc, take_left]) }
    fun _ _ => (asr t).symm).symm
private theorem eC1 (m : ℕ) :
    subwordOrdinal ({ w : List (Fin 1) | w.length < m } : Set (List (Fin 1))) =
      (m : Ordinal.{0}) := by
 let L : Set (List (Fin 1)) := { w | w.length < m }
 have hr : ∀ w : List (Fin 1), w = aR w.length 0 := fun w => by
  induction w with
  | nil => rfl
  | cons a ws ih =>
    dsimp only [aR] at ih ⊢; rw [Subsingleton.elim a 0, bV, replicate_succ, ← ih]
 have hS : ∀ u v : List (Fin 1), u <+ v ↔ u.length ≤ v.length := fun u v =>
  ⟨List.Sublist.length_le, fun h => by rw [hr u, hr v]; exact eD8 h⟩
 let e : Fin m ≃ L :=
  { toFun := fun i => ⟨replicate i.1 0, by simp [L, i.2]⟩
    invFun := fun u => ⟨u.1.length, u.2⟩
    left_inv := fun i => Fin.ext (length_replicate ..)
    right_inv := fun u => bQ (hr u.1).symm }
 refine aS (kF.mpr fun r hw eX => ?_) ?_
 · have := hw; have : @type L r hw = type ((· < ·) : Fin m → Fin m → Prop) :=
    Quotient.sound ⟨(RelIso.ofSurjective (RelEmbedding.ofMonotone e fun {i j} h0 =>
     eX (e i) (e j) ((hS ..).mpr (by simpa [e] using h0.le)) fun h =>
      h0.ne (e.injective h)) e.surjective).symm⟩
   rw [this, type_fin]
 · simpa [type_fin] using eT
    ((· < ·) : Fin m → Fin m → Prop) e fun i j h0 h =>
     not_lt_of_ge (by simpa [e] using (hS ..).mp h) h0
private theorem vZ : ∀ (k : ℕ) {B : Ordinal.{0}},
    B < ω ^ (k : Ordinal.{0}) →
      ∃ e : EP, expPolyNormal e ∧ (∀ p ∈ e, p.1 < k) ∧ evalExpPoly e = B
  | 0, B, hβ => by
    rw [Nat.cast_zero, opow_zero, Order.lt_one_iff] at hβ
    exact ⟨[], trivial, fun _ h => (bK h).elim, hβ.symm⟩
  | k + 1, B, hβ => by
    have hp : (0 : Ordinal.{0}) < ω ^ (k : Ordinal.{0}) := bY _ bH
    obtain ⟨c, hc⟩ := lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt hp.ne').mp
     (by rwa [Nat.cast_succ, opow_add_one] at hβ))
    obtain ⟨e, hn, hd, he⟩ := vZ k (Ordinal.mod_lt B hp.ne')
    have h0 : ω ^ (k : Ordinal.{0}) * (c : Ordinal.{0}) + evalExpPoly e = B := by
     rw [← hc, he]; exact Ordinal.div_add_mod B (ω ^ (k : Ordinal.{0}))
    by_cases h1 : c = 0
    · subst h1; simp only [Nat.cast_zero, mul_zero, zero_add] at h0
      exact ⟨e, hn, fun p hp => lt_succ_of_lt (hd p hp), h0⟩
    · exact ⟨(k, c) :: e, eE.mpr ⟨pos_of_ne_zero h1, hn, hd⟩,
       fun p hp => (aE.mp hp).elim (fun h => h ▸ fK k)
        fun h => lt_succ_of_lt (hd p h), h0⟩
private theorem xN : ∀ {c : OrdCNF} {t : EP × ℕ},
    ordCNFNormal c → t ∈ c → expPolyNormal t.1 ∧ ω ^ evalExpPoly t.1 ≤ evalOrdCNF c
  | [], _, _, h => (bK h).elim
  | (_, _) :: _, _, hn, h => (aE.mp h).elim
    (fun e => by
      subst e; exact ⟨hn.1, (le_mul_of_one_le_right' (Nat.one_le_cast.mpr hn.2.1)).trans lF⟩)
    fun hm => let p := xN hn.2.2.1 hm; ⟨p.1, p.2.trans le_add_self⟩
private theorem eA2 (k : ℕ) : ∀ G < ω ^ (ω ^ (k : Ordinal.{0})),
    ∃ c : OrdCNF, ordCNFNormal c ∧ (∀ t ∈ c, ∀ p ∈ t.1, p.1 < k) ∧ evalOrdCNF c = G := fun G =>
  Ordinal.lt_wf.induction G (motive := fun G => G < ω ^ (ω ^ (k : Ordinal.{0})) →
    ∃ c : OrdCNF, ordCNFNormal c ∧ (∀ t ∈ c, ∀ p ∈ t.1, p.1 < k) ∧ evalOrdCNF c = G)
    fun G ih hγ => by
    by_cases h0 : G = 0
    · exact ⟨[], trivial, fun _ h => (bK h).elim, h0.symm⟩
    · let B := log ω G
      have lE : ω ^ B ≤ G := opow_log_le_self ω h0; have hp : (0 : Ordinal.{0}) < ω ^ B := bY _ bH
      obtain ⟨m, hm⟩ := lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt hp.ne').mp
        (by rw [← opow_succ]; exact lt_opow_succ_log_self aX G))
      have hr : G % ω ^ B < ω ^ B := Ordinal.mod_lt G hp.ne'
      have hdv := Ordinal.div_add_mod G (ω ^ B); have hmp : 0 < m := pos_of_ne_zero fun z =>
        bJ lE (by rw [← hdv, hm, z, Nat.cast_zero, mul_zero, zero_add]; exact hr)
      obtain ⟨c, h2, cD, h3⟩ := ih _ (hr.trans_le lE) (hr.trans (lE.trans_lt hγ))
      obtain ⟨e, eN, hed, h4⟩ := vZ k
        ((cG aX).mp (lE.trans_lt hγ))
      refine ⟨(e, m) :: c, ⟨eN, hmp, h2, fun t ht => ?_⟩, fun t ht =>
        (mem_cons.mp ht).elim (fun h => h ▸ hed) (cD t), by simpa [evalOrdCNF, h4, h3, ← hm]⟩
      obtain ⟨tN, h1⟩ := xN h2 ht
      exact (eW tN eN).mpr
        ((cG aX).mp (h4 ▸ h1.trans_lt (h3 ▸ hr)))

/-! ## Section 7. Exact Realizable Spectrum of Regular Subword Ordinals (Theorem 5) -/

private noncomputable def tU : List ℕ → Ordinal.{0}
  | [] => 0
  | d :: ds => ω ^ (d : Ordinal.{0}) + tU ds
private theorem eB4 (x : ℕ) : ∀ {l : List ℕ},
    (∀ z ∈ l, z ≤ x) → l.Pairwise (· ≥ ·) →
      ∃ k : ℕ, ∃ r < ω ^ (x : Ordinal.{0}),
        tU l = ω ^ (x : Ordinal.{0}) * (k : Ordinal.{0}) + r
  | [], _, _ => ⟨0, 0, Ordinal.opow_pos _ omega0_pos, by simp [tU]⟩
  | y :: ys, hl, hp => by
    have h0 := cS.mp hp
    rcases cP (hl y aC) with hy | rfl
    · refine ⟨0, tU (y :: ys), ?_, by simp⟩
      have lT : ∀ {m : List ℕ}, (∀ z ∈ m, z < x) → tU m < ω ^ (x : Ordinal.{0}) := by
       intro m; induction m with
       | nil => exact fun _ => bY _ bH
       | cons z zs iz =>
         intro hm; exact (uT _ _).trans_lt (eD ((cG aX).mpr (iB.mpr (hm z aC)))
          (iz fun w hw => hm w (aD _ hw)))
      exact lT fun z hz => (aE.mp hz).elim (fun e => e ▸ hy)
       fun m => lt_of_le_of_lt (h0.1 z m) hy
    · obtain ⟨k, r, hr, he⟩ := eB4 y (fun z m => hl z (aD _ m)) h0.2
      refine ⟨k + 1, r, hr, ?_⟩
      rw [tU, he, ← add_assoc, Nat.cast_succ, dG]
      have h1k : ω ^ (y : Ordinal.{0}) + ω ^ (y : Ordinal.{0}) * (k : Ordinal.{0}) =
       ω ^ (y : Ordinal.{0}) * (k : Ordinal.{0}) + ω ^ (y : Ordinal.{0}) := by
       have := mul_add (ω ^ (y : Ordinal.{0})) 1 (k : Ordinal.{0})
       rw [mul_one, show (1 : Ordinal.{0}) + (k : Ordinal.{0}) = (k : Ordinal.{0}) + 1 by
        norm_cast; omega, dG] at this; exact this.symm
      rw [h1k]
private theorem eD0 {d : ℕ} {ds : List ℕ}
    (lE : ∀ x ∈ ds, x ≤ d) (pW : ds.Pairwise (· ≥ ·)) :
    ordNAdd (ω ^ (d : Ordinal.{0})) (tU ds) = ω ^ (d : Ordinal.{0}) + tU ds := by
 obtain ⟨k, r, hr, he⟩ := eB4 d lE pW; have h1 := kS (d : Ordinal.{0}) 0 k hr
 have h2 := kS (d : Ordinal.{0}) 0 (k + 1) hr; simp only [add_zero, kG] at h1 h2
 rw [he, ← h1, ← oN, eY, h2, h1, ← add_assoc]
 have hc := (mul_add (ω ^ (d : Ordinal.{0})) 1 (k : Ordinal.{0})).symm
 rw [mul_one, show (1 : Ordinal.{0}) + (k : Ordinal.{0}) = ((k + 1 : ℕ) : Ordinal.{0}) by
  norm_cast; omega] at hc
 rw [hc]
private def xZ {n : ℕ} (hn : 2 ≤ n) : List ℕ → RE (Fin n)
  | [] => 1
  | d :: ds =>
    tF ((finRange n).filter fun a => Nat.ble a.1 d) *
     (.char ⟨n - 1, by omega⟩ * xZ hn ds)
private theorem eC8 {A : Type} (P Q : RE A) (c : A) (w : List A) :
    w ∈ (P * (.char c * Q)).matches' ↔ ∃ u ∈ P.matches', ∃ v ∈ Q.matches', u ++ c :: v = w := by
 rw [yQ]; exact ⟨fun ⟨u, hu, _, h2, e2⟩ => let ⟨_, h3, v, hv, e1⟩ := (yQ _ _ _).mp h2
  ⟨u, hu, v, hv, by rw [← e2, ← e1, cX.mp h3, sng]⟩,
  fun ⟨u, hu, v, hv, e⟩ => ⟨u, hu, c :: v, (yQ _ _ _).mpr ⟨[c], rfl, v, hv, rfl⟩, e⟩⟩
private theorem eC0 {n : ℕ} (hn : 2 ≤ n) : ∀ (ds : List ℕ),
    ds.Pairwise (· ≥ ·) → (∀ d ∈ ds, d ≤ n - 2) →
      (∀ w ∈ (xZ hn ds).matches', w.count ⟨n - 1, by omega⟩ = ds.length) ∧
      subwordOrdinal ((xZ hn ds).matches' : Set (List (Fin n))) = ω ^ tU ds
  | [], _, _ => ⟨fun _ h => cX.mp h ▸ rfl,
     by change subwordOrdinal ({[]} : Set _) = _; simp [tU, subwordOrdinal_singleton]⟩
  | d :: ds, pW, bD => by
    let h0 : Fin n := ⟨n - 1, by omega⟩; let S := (finRange n).filter (Nat.ble ·.1 d)
    have hd := bD d aC; obtain ⟨h1, h2⟩ := cS.mp pW
    obtain ⟨hc, ho⟩ := eC0 hn ds h2 fun x m => bD x (aD _ m)
    have hm (w : List (Fin n)) := eC8 (tF S) (xZ hn ds) h0 w
    have h3 : ∀ u ∈ (tF S).matches', h0 ∉ u := fun u hu m => by
     have := le_of_ble_eq_true (mem_filter.mp ((xF S u).mp hu h0 m)).2; simp [h0] at this; omega
    have sL : S.length = d + 1 := by
     rw [← fT ((jD n).filter _), ← Finset.card_range (d + 1)]
     exact Finset.card_bij (fun (a : Fin n) _ => a.1)
      (fun a h => Finset.mem_range.mpr (by simp only [dE, aA, jA, true_and, aU] at h; omega))
      (fun _ _ _ _ => Fin.ext) fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
       by simp only [dE, aA, jA, true_and, aU]; have := Finset.mem_range.mp hk; omega, rfl⟩
    have aO : subwordOrdinal ((tF S).matches' : Set (List (Fin n))) = ω ^ (ω ^ (d : Ordinal)) := by
     rw [show ((tF S).matches' : Set _) = { w | ∀ a ∈ w, a ∈ S } from ext (xF S)]
     have hw := tY ((jD n).filter _) (jQ (by rw [sL]; exact bM d)); rwa [sL, asc] at hw
    refine ⟨fun w hw => by
      obtain ⟨u, hu, v, hv, rfl⟩ :=
       (hm w).mp hw; rw [jE, count_cons_self, jN.mpr (h3 u hu), hc v hv, bV]; omega,
     aS (by rw [show ((xZ hn (d :: ds)).matches' : Set _) = _ from ext hm, tU,
      ← eD0 h1 h2]; exact xW h0 aO.le ho.le)
      (by have hg := vV (L :=
           ((xZ hn (d :: ds)).matches' : Set _)) h0 h3 fun u hu v hv =>
            (hm _).mpr ⟨u, hu, v, hv, rfl⟩; rwa [aO, ho, ← opow_add] at hg)⟩
private def qT : EP → List ℕ
  | [] => []
  | (d, c) :: xs => aR c d ++ qT xs
private theorem yY : ∀ {e : EP}, expPolyNormal e →
    (qT e).Pairwise (· ≥ ·) ∧ (∀ d ∈ qT e, ∃ p ∈ e, p.1 = d) ∧ tU (qT e) = evalExpPoly e
  | [], _ => ⟨.nil, fun _ h => (bK h).elim, rfl⟩
  | (d, c) :: xs, hn => by
    obtain ⟨_, hxn, lT⟩ := eE.mp hn; obtain ⟨pW, hM, eV⟩ := yY hxn
    have rP : ∀ k, (aR k d ++ qT xs).Pairwise (· ≥ ·) ∧ tU (aR k d ++ qT xs) =
      ω ^ (d : Ordinal.{0}) * (k : Ordinal.{0}) + tU (qT xs) := fun k => by
     induction k with
     | zero => exact ⟨pW, by simp⟩
     | succ k ih =>
       refine ⟨cS.mpr ⟨fun x hx => (aP.mp hx).elim (fun h => (eq_of_mem_replicate h).le) fun h =>
         let ⟨p, hp, he⟩ := hM x h; (he ▸ lT p hp).le, ih.1⟩, ?_⟩
       dsimp only [aR]; rw [replicate_succ, iE, tU, ih.2, ← add_assoc,
        show ω ^ (d : Ordinal.{0}) + ω ^ (d : Ordinal.{0}) * (k : Ordinal.{0}) =
         ω ^ (d : Ordinal.{0}) * ((k + 1 : ℕ) : Ordinal.{0}) by
         rw [show ((k + 1 : ℕ) : Ordinal.{0}) = 1 + (k : Ordinal.{0}) by
           norm_cast; omega, mul_add, mul_one]]
    exact ⟨(rP c).1, fun x hx => (aP.mp hx).elim
     (fun h => ⟨(d, c), aC, (eq_of_mem_replicate h).symm⟩) fun h =>
      let ⟨p, hp, he⟩ := hM x h; ⟨p, aD _ hp, he⟩,
     by change tU (aR c d ++ qT xs) = _; rw [(rP c).2, eV]; rfl⟩
private def xC {n : ℕ} (hn : 2 ≤ n) (ds : List ℕ) (bS : ℕ) :
    ℕ → RE (Fin n)
  | 0 => 0
  | j + 1 =>
    xC hn ds bS j +
     xZ hn ds * vQ (aR (bS + j + 1) ⟨n - 1, by omega⟩)
private def eF2 {n : ℕ} (hn : 2 ≤ n) : OrdCNF → ℕ → RE (Fin n)
  | [], _ => 0
  | (e, m) :: c, k =>
    let ds := qT e
    xC hn ds k m + eF2 hn c (k + ds.length + m)
private theorem eD2 {n : ℕ} (hn : 2 ≤ n) : ∀ (c : OrdCNF) (k : ℕ),
    ordCNFNormal c → (∀ t ∈ c, ∀ p ∈ t.1, p.1 < n - 1) →
      (∀ w ∈ (eF2 hn c k).matches', k < w.count ⟨n - 1, by omega⟩) ∧
      subwordOrdinal ((eF2 hn c k).matches' : Set (List (Fin n))) = evalOrdCNF c
  | [], _, _, _ => ⟨fun _ => False.elim, oJ⟩
  | (e, m) :: c, k, h0, bD => by
    let h1 : Fin n := ⟨n - 1, by omega⟩; let ds := qT e
    obtain ⟨pW, hdm, hde⟩ := yY h0.1; obtain ⟨mC, h5⟩ := eC0 hn ds pW fun d hd => by
     obtain ⟨p, hp, rfl⟩ := hdm d hd; have := bD (e, m) aC p hp; omega
    rw [hde] at h5
    have h2 : ∀ j, (∀ w ∈ (xC hn ds k j).matches',
      k < w.count h1 ∧ w.count h1 ≤ k + ds.length + j) ∧
     subwordOrdinal ((xC hn ds k j).matches' : Set _) = ω ^ evalExpPoly e * j := fun j => by
     induction j with
     | zero => exact ⟨fun _ => False.elim, by
        change subwordOrdinal (∅ : Set (List (Fin n))) = _; simp [subwordOrdinal_empty]⟩
     | succ j ih =>
       let h3 := aR (k + j + 1) h1; let R1 := xZ hn ds * vQ h3
       have oM : (R1.matches' : Set _) = { w | ∃ u ∈ (xZ hn ds).matches', u ++ h3 = w } := by
        ext w; change w ∈ (xZ hn ds * vQ h3).matches' ↔ _; rw [yQ, uW]
        exact ⟨fun ⟨u, hu, _, hv, e⟩ => ⟨u, hu, (cX.mp hv) ▸ e⟩, fun ⟨u, hu, e⟩ =>
          ⟨u, hu, h3, rfl, e⟩⟩
       have oC : ∀ w ∈ R1.matches', w.count h1 = k + ds.length + j + 1 := fun w hw => by
        obtain ⟨u, hu, rfl⟩ := (Set.ext_iff.mp oM w).mp hw; rw [jE, mC u hu, crs]; omega
       have h6 : subwordOrdinal (R1.matches' : Set _) = ω ^ evalExpPoly e :=
        (aH subwordOrdinal oM).trans ((tP _ h3).trans h5)
       exact ⟨fun w h => h.elim (fun h => ⟨(ih.1 w h).1, (ih.1 w h).2.trans (le_succ _)⟩) fun h =>
         by rw [oC w h]; exact ⟨by omega, by omega⟩,
        aS ((oF _ _).trans (by rw [ih.2, h6, oP, eY]))
         (by rw [Nat.cast_succ, dG, ← ih.2, ← h6]
             exact uV h1 (k + ds.length + j + 1) sul sur
              (fun w h => fY (ih.1 w h).2) fun w h => (oC w h).ge)⟩
    obtain ⟨cC, h4⟩ := eD2 hn c (k + ds.length + m) h0.2.2.1 fun t m => bD t (aD _ m)
    have hcl : evalOrdCNF c < ω ^ evalExpPoly e := by
     clear cC h4 h2 bD; induction c with
     | nil => exact bY _ bH
     | cons t ts ic =>
       obtain ⟨tN, _, hts, _⟩ := h0.2.2.1; have tE := (cG aX).mpr
        ((eW tN h0.1).mp (h0.2.2.2 t aC))
       exact (uT _ _).trans_lt (eD (oB (lB t.2) ((eW tN h0.1).mp (h0.2.2.2 t aC)))
        (ic ⟨h0.1, h0.2.1, hts, fun s m => h0.2.2.2 s (aD _ m)⟩))
    exact ⟨fun w => (·.elim (fun h => ((h2 m).1 w h).1) fun h =>
      lt_of_le_of_lt (by omega) (cC w h)),
     aS ((oF _ _).trans ((uQ (h2 m).2.le h4.le).trans_eq (eJ m hcl)))
      (by dsimp only [evalOrdCNF]; rw [← (h2 m).2, ← h4]
          exact uV h1 (k + ds.length + m + 1) subset_union_left
           sur (fun w h => fY ((h2 m).1 w h).2) cC)⟩
private theorem nQ {A B : Type} [Finite A] (e : A ≃ B) (L : Set (List A))
    (M : Set (List B)) (h : ∀ u, u ∈ L ↔ u.map e ∈ M) :
    subwordOrdinal L = subwordOrdinal M := by
 have : Finite B := Finite.of_equiv A e; exact kV
  { toFun := fun u => ⟨u.1.map e, (h u.1).mp u.2⟩
    invFun := fun v => ⟨v.1.map e.symm, (h _).mpr (by simp [List.map_map, Function.comp_def, v.2])⟩
    left_inv := fun _ => Subtype.ext (by simp [List.map_map, Function.comp_def])
    right_inv := fun _ => Subtype.ext (by simp [List.map_map, Function.comp_def]) }
  fun _ _ => ⟨(·.map e), fun s => let ⟨_, z, q⟩ := iZ.mp s; (dU.mpr e.injective q) ▸ z⟩

/-- Theorem 5 (Realizable Spectrum): `{0, 1}` if `|α| = 0`, else `[0, ω ^ (ω ^ (|α| - 1))]`. -/
theorem realizableSpectrum_eq (α : Type) [Fintype α] :
    { o : Ordinal | ∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ),
      subwordOrdinal (M.accepts : Set (List α)) = o } =
    if Fintype.card α = 0 then ({0, 1} : Set Ordinal)
    else Iic (ω ^ ω ^ ((Fintype.card α - 1 : ℕ) : Ordinal)) := by
 let n := dN α; let eα : α ≃ Fin n := equivFin α
 have tR {σ : Type} (M : DFA (Fin n) σ) : ∃ M' : DFA α σ,
  subwordOrdinal (M'.accepts : Set (List α)) = subwordOrdinal (M.accepts : Set (List (Fin n))) :=
  ⟨⟨fun s a => M.step s (eα a), M.start, M.accept⟩, nQ eα _ _ fun u => by
   suffices ∀ s, u.foldl (fun s a => M.step s (eα a)) s = (u.map eα).foldl M.step s from
    by change u.foldl _ M.start ∈ M.accept ↔ (u.map eα).foldl _ M.start ∈ M.accept; rw [this]
   induction u with | nil => exact fun _ => rfl | cons _ _ ih => exact fun _ => ih _⟩
 have h0 : subwordOrdinal ((⟨fun _ _ => (), (), univ⟩ : DFA α Unit).accepts : Set (List α)) =
  if n = 0 then 1 else ω ^ ω ^ ((n - 1 : ℕ) : Ordinal) := subwordOrdinal_univ α
 have h2 : (0 : Ordinal) ∈ { o | ∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ),
  subwordOrdinal (M.accepts : Set (List α)) = o } :=
  ⟨Unit, inferInstance, ⟨fun _ _ => (), (), ∅⟩, oJ⟩
 by_cases h1 : n = 0
 · have : IsEmpty α := card_eq_zero_iff.mp h1
   have eQ (L : Set (List α)) : L = {[]} ∨ L = ∅ := by
     classical
     exact (em ([] ∈ L)).imp
       (fun h => cZ fun w => by cases w with | nil => simp [h] | cons a => exact isEmptyElim a)
       (fun h => cZ fun w => by cases w with | nil => simp [h] | cons a => exact isEmptyElim a)
   rw [if_pos h1]; ext o; refine ⟨fun ⟨_, _, M, e⟩ => ?_, fun h => h.elim (· ▸ h2)
    (· ▸ ⟨Unit, inferInstance, _, (if_pos h1) ▸ h0⟩)⟩
   rcases eQ (M.accepts : Set (List α)) with h | h <;> simp [← e, h, subwordOrdinal_singleton,
                                                 subwordOrdinal_empty]
 · rw [if_neg h1]; ext o; refine ⟨fun ⟨_, _, M, e⟩ => e ▸ (oE (subset_univ _)).trans_eq
    (by simpa [n, h1] using subwordOrdinal_univ α), fun ho => ?_⟩
   rcases fD (mem_Iic.mp ho) with rfl | lT
   · exact ⟨Unit, inferInstance, _, (if_neg h1) ▸ h0⟩
   · by_cases n1 : n = 1
     · obtain ⟨m, rfl⟩ := lt_omega0.mp (by simpa [n, n1] using lT)
       let M : DFA (Fin 1) (Fin (m + 1)) := ⟨fun s _ =>
         ⟨min (s.1 + 1) m, by omega⟩, ⟨0, bM m⟩, { s | s.1 < m }⟩
       have eV : ∀ (w : List (Fin 1)) k (hk : k ≤ m), M.evalFrom ⟨k,
         by omega⟩ w = ⟨min (k + w.length) m, by omega⟩ := by
        intro w; induction w with
        | nil => exact fun k hk => Fin.ext (by simp [DFA.evalFrom, hk])
        | cons _ _ ih => exact fun k _ => (ih _ (min_le_right ..)).trans (Fin.ext (by simp; omega))
       obtain ⟨M', hM'⟩ := tR ⟨fun s a => M.step s (finCongr n1 a), M.start, M.accept⟩
       refine ⟨Fin (m + 1), inferInstance, M', hM'.trans ((nQ (finCongr n1) _
        (M.accepts : Set _) fun u => by
          change (u.foldl (fun s a =>
           M.step s (finCongr n1 a)) M.start) ∈ M.accept ↔
            ((u.map (finCongr n1)).foldl M.step M.start) ∈ M.accept; rw [foldl_map]).trans ?_)⟩
       rw [show (M.accepts : Set _) = { w | w.length < m } by
        ext w; change (M.evalFrom ⟨0, _⟩ w).1 < m ↔ _; rw [eV w 0 (bX m)]; simp only [Nat.zero_add,
          min_lt_iff, lt_irrefl, or_false]; rfl]
       exact eC1 m
     · have n2 : 2 ≤ n := by omega
       obtain ⟨c, hcn, cD, rfl⟩ := eA2 (n - 1) o lT; obtain ⟨σ, hσ, M, hM⟩ := qX (eF2 n2 c 0)
       obtain ⟨M', hM'⟩ := tR M; exact ⟨σ, hσ, M', hM'.trans (hM ▸ (eD2 n2 c 0 hcn cD).2)⟩

/-- Theorem 6a (Comment 2): for `w ≠ []`, `w`-avoiding words over `Fin n` have ordinal `ω ^ e`. -/
theorem subwordOrdinal_avoiding_single {α : Type} [Fintype α] (w : List α) :
    subwordOrdinal ({ u : List α | ¬ w <+ u } : Set (List α)) =
      if w = [] then 0 else if Fintype.card α = 0 then 1
      else if Fintype.card α = 1 then (w.length : Ordinal)
      else ω ^ (ω ^ ((Fintype.card α - 2 : ℕ) : Ordinal) * (w.length : Ordinal)) := by
 by_cases hw0 : w = []; · simp [hw0, subwordOrdinal_empty]
 let n := dN α; let eα : α ≃ Fin n := equivFin α
 rw [if_neg hw0, nQ eα ({ u : List α | ¬ w <+ u }) { v : List (Fin n) | ¬ w.map eα <+ v }
  fun _ => not_congr ⟨(·.map eα), fun s => let ⟨_, z, q⟩ := iZ.mp s; (dU.mpr eα.injective q) ▸ z⟩]
 by_cases hn0 : n = 0
 · have : IsEmpty (Fin n) := hn0 ▸ inferInstance
   rw [if_pos hn0, show ({ v : List (Fin n) | ¬ w.map eα <+ v } : Set _) = {[]} from cZ fun
    | [] => by simp [hw0] | a :: _ => (IsEmpty.false a).elim, subwordOrdinal_singleton]
 rw [if_neg hn0]; by_cases n1 : n = 1
 · have e1 := finCongr n1
   rw [if_pos n1, nQ e1 ({ v : List (Fin n) | ¬ w.map eα <+ v }) { v : List (Fin 1)
                                            | v.length < w.length } fun v =>
    ⟨fun h => show (v.map e1).length < w.length from fB fun g => h (by
     have hr (x : List (Fin 1)) : x = aR x.length 0 := lH.mpr ⟨rfl, fun a _ => Fin.eq_zero a⟩
     have hs : (w.map eα).map e1 <+ v.map e1 := by
       rw [hr ((w.map eα).map e1), hr (v.map e1)]; exact eD8 (by simpa using g)
     obtain ⟨_, z, q⟩ := iZ.mp hs; rwa [← dU.mpr e1.injective q] at z),
     fun l s => not_lt_of_ge (by simpa using s.length_le) (by simpa using l)⟩, eC1]
 rw [if_neg n1]; let g : Ordinal := ω ^ ((n - 2 : ℕ) : Ordinal)
 have nO (a : Fin n) : subwordOrdinal { u : List (Fin n) | a ∉ u } = ω ^ g := by
  have hl : ((finRange n).filter (· != a)).length = n - 1 := by
    simpa using xV (nodup_finRange n) (mem_finRange a)
  have h1 := tY ((jD n).filter _) (jQ (by rw [hl]; omega))
  have he : { u : List (Fin n) | ∀ c ∈ u, c ∈ (finRange n).filter (· != a) } = { u | a ∉ u } := by
   ext u; simp only [mem_ofPred, aA, jA, true_and, bne_iff_ne]
   exact ⟨fun h m => h a m rfl, fun h c m e => h (e ▸ m)⟩
  rw [he, hl, show n - 1 - 1 = n - 2 by omega] at h1; exact h1
 have go : ∀ x : List (Fin n), x ≠ [] →
  subwordOrdinal { v : List (Fin n) | ¬ x <+ v } = ω ^ (g * (x.length : Ordinal)) := by
  intro x; induction x with
  | nil => intro h; cases h rfl
  | cons a xs ih =>
    intro _
    have sP (v : List (Fin n)) : ¬ a :: xs <+ v ↔ a ∉ v ∨ ∃ u, a ∉ u ∧ ∃ t,
      ¬ xs <+ t ∧ u ++ a :: t = v := by
     induction v with
     | nil => simp
     | cons b vs iv =>
       by_cases e : b = a
       · subst e; exact ⟨fun h => Or.inr ⟨[], bK, vs, (h <| .cons_cons b ·), rfl⟩,
          fun h s => h.elim (· aC) fun ⟨u, hu, _, ht, eq⟩ => by
           rcases u with _ | _ <;> cases eq
           · cases s with | cons _ s => exact ht ((jM ..).trans s) | cons_cons _ s => exact ht s
           · exact hu aC⟩
       · exact ⟨fun h => (iv.mp (h <| .cons b ·)).imp (fun n m => (aE.mp m).elim (e ∘ Eq.symm) n)
          fun ⟨u, hu, t, ht, q⟩ => ⟨b :: u, fun m =>
            (aE.mp m).elim (e ∘ Eq.symm) hu, t, ht, q ▸ rfl⟩,
          fun h s => by
           have s' : a :: xs <+ vs := by cases s with
             | cons _ s => exact s
             | cons_cons => cases e rfl
           exact h.elim (· (aD b (s'.subset aC))) fun ⟨u, hu, t, ht, q⟩ => by
            rcases u with _ | _ <;> cases q; · exact e rfl
            · exact iv.mpr (Or.inr ⟨_, hu ∘ aD _, t, ht, rfl⟩) s'⟩
    rcases xs with _ | ⟨b, bs⟩
    · simpa using nO a
    · have h0 := ih (jH b bs); refine aS ?_ ?_
      · refine (uE (L2 := { w | ∃ u ∈ ({ x : List (Fin n) | a ∉ x } : Set _), ∃ v ∈ ({[] } ∪ { w
                              | ∃ t ∈ ({ x : List (Fin n) | ¬ b :: bs <+ x } : Set _),
                                                            t ++ [a] = w } : Set _),
                                                             u ++ a :: v = w }) (· ++ [a]) (fun v hv
                                                              => ((sP v).mp hv).elim
         (fun hn => ⟨v, hn, [], Or.inl rfl, rfl⟩)
         fun ⟨u, hu, t, ht, q⟩ =>
           ⟨u, hu, t ++ [a], Or.inr ⟨t, ht, rfl⟩, by simp [← q, append_assoc]⟩)
         (asr [a]).mp).trans
         ((xW a (nO a).le (eD5 (mul_pos (opow_pos _ omega0_pos) (by simp))
          ((tP { t | ¬ b :: bs <+ t } [a]).trans h0).le)).trans_eq
          (by rw [eY]; rfl))
      · have hg := vV a (A := { x : List (Fin n) | a ∉ x }) (B := { x : List (Fin n)
                                                 | ¬ b :: bs <+ x }) (L :=
                                                   { v | ¬ a :: b :: bs <+ v }) (fun _ h =>
                                                         h) fun u hu t ht =>
                                                          (sP _).mpr (Or.inr ⟨u, hu, t, ht, rfl⟩)
        rw [nO a, h0, ← opow_add] at hg
        simpa only [length_cons,
          show g + g * ((bs.length + 1 : ℕ) : Ordinal) = g * ((bs.length + 1 + 1 : ℕ) : Ordinal) by
         rw [show ((bs.length + 1 + 1 : ℕ) : Ordinal) = 1 + ((bs.length + 1 : ℕ) : Ordinal) by
           norm_cast; omega, mul_add, mul_one]] using hg
 have hg := go (w.map eα) (by simpa using hw0); rwa [length_map] at hg

private abbrev sAS := @subwordOrdinal_avoiding_single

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
private def kE (w : List ℕ) (p a : ℕ) : ℕ :=
  match w[p]? with
  | some c => if Nat.beq c a then p + 1 else p
  | none => p
private theorem yU (w u : List ℕ) :
    let p := u.foldl (kE w) 0
    p ≤ w.length ∧ ∀ k ≤ w.length, w.take k <+ u ↔ k ≤ p := by
 induction u using reverseRecOn with
 | nil => exact ⟨bX _, fun k hk => ⟨fun h => by
    have := h.length_le; rw [jK, length_nil] at this; omega,
    fun h => by simp [eq_zero_of_le_zero h]⟩⟩
 | append_singleton u a ih =>
   let p := u.foldl (kE w) 0
   simp only [fV, bU, iU]
   change kE w p a ≤ w.length ∧ ∀ k ≤ w.length, w.take k <+ u ++ [a] ↔ k ≤ kE w p a
   obtain ⟨pL, h3⟩ := ih; have h4 : ∀ {q : ℕ} (hq : q < w.length), w.take (q + 1) <+ u ++ [a] →
    w.take (q + 1) <+ u ∨ (w.take q <+ u ∧ w[q] = a) := fun {q} hq h5 => by
    rw [take_add_one, aK hq, Option.toList_some] at h5 ⊢
    obtain ⟨l, r, he, h1, h2⟩ := sublist_append_iff.mp h5
    cases r using reverseRecOn with
    | nil => rw [jJ] at he; exact Or.inl (he ▸ h1)
    | append_singleton r' c =>
      rw [← aJ] at he
      obtain ⟨hl, hr0⟩ := append_inj' he rfl; have hcw : w[q] = c := singleton_inj.mp hr0
      have hre : r' = [] := dD (by
        have h0 := h2.length_le; simp only [cQ, bV, length_nil] at h0; omega)
      rw [hre, jJ] at hl
      exact Or.inr ⟨hl ▸ h1, hcw.trans (List.mem_singleton.mp (h2.subset (by simp)))⟩
   rcases cP pL with lT | eQ
   · have gG : w[p]? = some w[p] := aK lT; by_cases hca : w[p] = a
     · rw [show kE w p a = p + 1 by simp [kE, gG, hca]]
       refine ⟨lT, fun k hk => ⟨fun hs => ?_, fun hk' => ?_⟩⟩
       · by_contra gT
         rcases h4 (by omega : p + 1 < w.length)
          ((take_sublist_take_left (by omega)).trans hs) with h | ⟨h, _⟩
         · have := (h3 (p + 2) (by omega)).mp h; omega
         · have := (h3 (p + 1) lT).mp h; omega
       · rcases Nat.eq_or_lt_of_le hk' with rfl | hk''
         · rw [take_add_one, gG, Option.toList_some, hca]
           exact ((h3 p pL).mpr le_rfl).append (.refl [a])
         · exact ((h3 k (by omega)).mpr (by omega)).trans (jT u [a])
     · rw [show kE w p a = p by simp [kE, gG,
        bG.mpr fun h => hca (bF.mp h)]]
       refine ⟨pL, fun k hk => ⟨fun hs => ?_, fun hk' => ((h3 k hk).mpr hk').trans (jT u [a])⟩⟩
       by_contra gT
       rcases h4 lT ((take_sublist_take_left (by omega)).trans hs) with h | ⟨_, hc⟩
       · exact not_succ_le_self p ((h3 (p + 1) lT).mp h)
       · exact hca hc
   · rw [show kE w p a = p by rw [kE, getElem?_eq_none eQ.ge]]
     exact ⟨pL, fun k hk => ⟨fun _ => by omega, fun hk' =>
      ((h3 k hk).mpr hk').trans (jT u [a])⟩⟩

theorem dfaLanguage_avoidingDFA (n : ℕ) (ws : List (List ℕ)) :
    dfaLanguage (avoidingDFA n ws) = { u : List ℕ | (∀ a ∈ u, a < n) ∧ ∀ w ∈ ws, ¬ w <+ u } := by
 have cD : ∀ vs ps, Forall₂ (fun (v : List ℕ) p => p ≤ v.length) vs ps →
  avoidingEncode vs ps < avoidingStateCount vs ∧ avoidingDecode vs (avoidingEncode vs ps) = ps := by
  intro vs ps h; induction h with
  | nil => exact ⟨Nat.zero_lt_one, rfl⟩
  | @cons v p vs ps hp _ ih =>
    have lT := fY hp
    exact ⟨(Nat.add_lt_add_right lT _).trans_le (by
      have := lW (v.length + 1) ih.1; rwa [Nat.mul_succ, cT] at this),
     by simp only [avoidingDecode, avoidingEncode, add_mul_mod_self_left, mod_eq_of_lt lT,
         add_mul_div_left _ _ (bM _), div_eq_of_lt lT, Nat.zero_add, ih.2]⟩
 have h0 : avoidingEncode ws (ws.map fun _ => 0) = 0 := by
  induction ws with | nil => rfl
                    | cons _ _ ih => simp only [dZ, avoidingEncode, ih, Nat.mul_zero, Nat.add_zero]
 have f2 (u : List ℕ) : Forall₂ (fun (v : List ℕ) p => p ≤ v.length) ws (ws.map (fun v =>
   u.foldl (kE v) 0)) := by
  clear h0; induction ws with | nil => exact .nil | cons w _ ih => exact .cons (yU w u).1 ih
 let q := avoidingStateCount ws
 let st (s a : ℕ) :=
   match (avoidingDFA n ws).2.2.1.lookup (s, a) with | some t => if t < q then t else s | none => s
 have hU (u : List ℕ) : (∀ a ∈ u, a < n) → u.foldl st 0 = avoidingEncode ws (ws.map fun v =>
   u.foldl (kE v) 0) := by
  induction u using reverseRecOn with
  | nil => exact fun _ => h0.symm
  | append_singleton u a ih =>
    intro hu; obtain ⟨lT, dC⟩ := cD ws _ (f2 u)
    have zP : ∀ vs : List (List ℕ), (vs.zip (vs.map (fun v => u.foldl (kE v) 0))).map
     (fun x => kE x.1 x.2 a) = vs.map (fun v => (u ++ [a]).foldl (kE v) 0) := fun vs => by
     induction vs with | nil => rfl | cons _ _ iv => simp only [dZ, zip_cons_cons, fV, bU, iU, iv]
    rw [fV, bU, iU, ih fun x m => hu x (jG _ m)]
    dsimp only [st, avoidingDFA]; rw [wC (q := q) (n := n) _ lT (hu a (by simp))]
    dsimp only; rw [dC]
    have e1 : avoidingEncode ws (map (fun wp : List ℕ × ℕ =>
      match wp.1[wp.2]? with | some c => if c.beq a = true then wp.2 + 1 else wp.2 | none => wp.2)
     (ws.zip (map (fun v => foldl (kE v) 0 u) ws))) = avoidingEncode ws (map (fun v =>
       foldl (kE v) 0 (u ++ [a])) ws) := aH _ (zP ws)
    rw [e1]; exact if_pos (cD ws _ (f2 (u ++ [a]))).1
 ext u; change 0 < q ∧ (∀ a ∈ u,
   a < n) ∧ _ ↔ _; rw [and_iff_right (show 0 < q from h0 ▸ (cD ws _ (f2 [])).1)]
 refine and_congr_right fun hu => ?_
 change u.foldl st 0 ∈ (avoidingDFA n ws).2.2.2.2 ↔ _; rw [hU u hu]
 obtain ⟨lT, dC⟩ := cD ws _ (f2 u); simp only [avoidingDFA, aA, aM, lT, true_and, dC, lK]
 rw [show (∀ x ∈ ws.zip (ws.map (fun v => u.foldl (kE v) 0)), x.2.blt x.1.length = true) ↔
  ∀ w ∈ ws, u.foldl (kE w) 0 < w.length by
  have hA : ∀ vs : List (List ℕ), (∀ x ∈ vs.zip (vs.map (fun v =>
    u.foldl (kE v) 0)), x.2.blt x.1.length = true) ↔ ∀ w ∈ vs, u.foldl (kE w) 0 < w.length := by
   intro vs; induction vs with
     | nil => simp
     | cons v vs iv =>
      rw [map_cons, zip_cons_cons]; simp only [mem_cons, forall_eq_or_imp,
       blt_eq]; exact and_congr_right fun _ => by simpa only [blt_eq] using iv
  exact hA ws]
 exact _root_.forall₂_congr fun w _ => by
  obtain ⟨pL, iF⟩ := yU w u; have hf := take_length (l := w) ▸ iF w.length le_rfl
  exact ⟨fun hl hs => not_le_of_gt hl (hf.mp hs), fun hn =>
    jF pL (hn ∘ hf.mpr ∘ le_of_eq ∘ Eq.symm)⟩
private abbrev dAV := @dfaLanguage_avoidingDFA

theorem subwordOrdinal_avoiding_finite (n : ℕ) (ws : List (List ℕ)) :
    subwordOrdinal { u : List ℕ | (∀ a ∈ u, a < n) ∧ ∀ w ∈ ws, ¬ w <+ u } =
      evalOrdCNF (computeDFAOrdinal (avoidingDFA n ws)) ∧
    ∃ o : ONote, o.NF ∧ encodeONote o = computeDFAOrdinalCode (avoidingDFA n ws) ∧
      subwordOrdinal { u : List ℕ | (∀ a ∈ u, a < n) ∧ ∀ w ∈ ws, ¬ w <+ u } = o.repr := by
 rw [← dAV n ws]; obtain ⟨hN, hE⟩ := sDF (avoidingDFA n ws); obtain ⟨hR, hF⟩ := oNF hN
 exact ⟨hE, _, hF, (encodeOrdCNF_eq _).symm, hE.trans hR.symm⟩

def finWords (n : ℕ) : ℕ → List (List (Fin n))
  | 0 => [[]]
  | N + 1 => (List.finRange n).flatMap fun a => (finWords n N).map (a :: ·)

/-! ## Section 9. Word Growth Versus Subword Ordinals and Comment 1 (Theorem 7) -/

noncomputable def langCountLen {n : ℕ} (L : Set (List (Fin n))) (N : ℕ) : ℕ :=
  ((finWords n N).filter fun w => @ite Bool (w ∈ L) (Classical.propDecidable _) true false).length

noncomputable def langCountLe {n : ℕ} (L : Set (List (Fin n))) (N : ℕ) : ℕ :=
  (List.range (N + 1)).foldr (fun k acc => langCountLen L k + acc) 0
private theorem nN {A B : Type} {xs : List A} {f : A → List B}
    (hf : ∀ a ∈ xs, (f a).Nodup)
    (hd : xs.Pairwise fun a b => ∀ w, w ∈ f a → w ∈ f b → False) : (xs.flatMap f).Nodup := by
 induction xs with
 | nil => exact .nil
 | cons a xs ih =>
   obtain ⟨ha, hxs⟩ := cS.mp hd
   exact (hf a aC).append
    (ih (fun b hb => hf b (aD _ hb)) hxs) fun w h1 h2 => by
     obtain ⟨b, hb, hwb⟩ := aQ.mp h2; exact ha b hb w h1 hwb
private theorem kQ (n N : ℕ) :
    (finWords n N).Nodup ∧ (finWords n N).length = n ^ N ∧
      ∀ w : List (Fin n), w ∈ finWords n N ↔ w.length = N := by
 induction N with
 | zero => exact ⟨nodup_singleton [], rfl, fun w => by cases w <;> simp [finWords]⟩
 | succ N ih =>
   refine ⟨nN (fun a _ => ih.1.map (cons_injective))
    (List.Pairwise.imp (fun {a b} (h : a ≠ b) _ h1 h2 => by
     obtain ⟨_, _, rfl⟩ := aF.mp h1; obtain ⟨_, _, e⟩ := aF.mp h2
     exact h (List.cons.inj e).1.symm) (jD n)), ?_, fun w => ?_⟩
   · have : ∀ l : List (Fin n),
      (l.flatMap fun a => (finWords n N).map (a :: ·)).length = l.length * n ^ N := fun l => by
      induction l with
      | nil => simp
      | cons _ _ il => simp [il, ih.2.1, Nat.succ_mul, Nat.add_comm]
     rw [finWords, this, length_finRange, fQ, fP]
   · cases w with
     | nil => simp [finWords]
     | cons a ws => simp [finWords, ih.2.2 ws]
private theorem kC {n N : ℕ} {L : Set (List (Fin n))} {xs : List (List (Fin n))}
    (nD : xs.Nodup) (hiff : ∀ w, w ∈ xs ↔ w.length = N ∧ w ∈ L) :
    langCountLen L N = xs.length := by
 classical
 have h0 := (kQ n N); rw [langCountLen, ← fT (h0.1.filter _), ← fT nD]
 congr 1; ext w; simp [h0.2.2, hiff]
private theorem eA0 {n N : ℕ} {L : Set (List (Fin n))} {xs : List (List (Fin n))}
    (nD : xs.Nodup) (hm : ∀ w ∈ xs, w.length ≤ N ∧ w ∈ L) :
    xs.length ≤ langCountLe L N := by
 classical
 let all := (List.range (N + 1)).flatMap fun k => (finWords n k).filter fun w =>
  @ite Bool (w ∈ L) (Classical.propDecidable _) true false
 have h0 : all.length = langCountLe L N := by
  dsimp only [all, langCountLe]; generalize List.range (N + 1) = ks
  induction ks with | nil => rfl | cons k ks ih => simp only [flatMap_cons, cQ, foldr_cons, ih]; rfl
 have h3 : all.Nodup := nN
  (fun k _ => (kQ n k).1.filter _)
  (List.Pairwise.imp (fun {a b} (h : a ≠ b) w h1 h2 => h (by
   rw [← ((kQ n a).2.2 w).mp (aA.mp h1).1, ← ((kQ n b).2.2 w).mp (aA.mp h2).1])) dQ)
 rw [← h0, ← fT h3, ← fT nD]; exact fcl fun w hw => by
  obtain ⟨hl, hL⟩ := hm w (dE.mp hw)
  exact dE.mpr (aQ.mpr ⟨w.length, aM.mpr (by omega),
   aA.mpr ⟨((kQ n w.length).2.2 w).mpr rfl, if_pos hL⟩⟩)
private theorem eC3 {n N : ℕ} {L : Set (List (Fin n))} {ι : Type} [Fintype ι]
    (f : ι → List (Fin n)) (iJ : Injective f)
    (hm : ∀ x, (f x).length ≤ N ∧ f x ∈ L) : dN ι ≤ langCountLe L N := by
 let e := equivFin ι
 have := eA0 (((jD _).map e.symm.injective).map iJ)
  fun w hw => by obtain ⟨x, _, rfl⟩ := aF.mp hw; exact hm x
 simpa using this
private def gW {n : ℕ} (B : List (List (Fin n))) : ℕ → List (List (Fin n))
  | 0 => [[]]
  | k + 1 => B.flatMap fun b => (gW B k).map (b ++ ·)
private theorem eC4 {n M : ℕ} {B : List (List (Fin n))} (nD : B.Nodup)
    (hlen : ∀ b ∈ B, b.length = M) (k : ℕ) :
    (gW B k).Nodup ∧ (gW B k).length = B.length ^ k ∧ ∀ w, w ∈ gW B k ↔ ∃ L : List (List (Fin n)),
        L.length = k ∧ (∀ b ∈ L, b ∈ B) ∧ L.flatten = w := by
 induction k with
 | zero => exact ⟨dV [], rfl, fun w => ⟨fun h => ⟨[], rfl, fun _ m => (bK m).elim, (bC.mp h).symm⟩,
     fun ⟨L, hl, _, hf⟩ => by rw [← hf, eq_nil_of_length_eq_zero hl]; simp [gW]⟩⟩
 | succ k ih =>
   refine ⟨nN (fun b _ => ih.1.map (append_right_injective b))
    (List.Pairwise.imp_of_mem (fun {a b} ha hb (h : a ≠ b) _ h1 h2 => by
     obtain ⟨u, _, rfl⟩ := aF.mp h1; obtain ⟨v, _, e⟩ := aF.mp h2
     exact h (append_inj_left e.symm ((hlen a ha).trans (hlen b hb).symm))) nD), ?_, fun w => ?_⟩
   · have : ∀ l : List (List (Fin n)), (l.flatMap fun b => (gW B k).map (b ++ ·)).length =
       l.length * B.length ^ k := fun l => by
      induction l with
      | nil => simp
      | cons _ _ il => simp [il, ih.2.1, Nat.succ_mul, Nat.add_comm]
     rw [gW, this, fQ, fP]
   · simp only [gW, aQ, aF, ih.2.2]
     refine ⟨fun ⟨b, hb, _, ⟨L, hl, hL, e1⟩, e2⟩ => by
       subst e1; subst e2; exact ⟨b :: L, by simp [hl], fun x hx =>
      (aE.mp hx).elim (fun e => e ▸ hb) (hL x), rfl⟩, fun ⟨L, hl, hL, hf⟩ => ?_⟩
     cases L with
     | nil => cases hl
     | cons b L =>
       exact ⟨b, hL b aC, L.flatten, ⟨L, Nat.succ.inj hl, fun x hx => hL x (aD _ hx), rfl⟩, hf⟩
private def vN {n : ℕ} (B : List (List (Fin n))) : Set (List (Fin n)) :=
  ((uC (B.map vQ)).star).matches'
private theorem sY {n : ℕ} (B : List (List (Fin n))) (w : List (Fin n)) :
    w ∈ vN B ↔ ∃ k, w ∈ gW B k := by
 change (∃ L : List (List (Fin n)), w = L.flatten ∧ ∀ y ∈ L, y ∈ (uC (B.map vQ)).matches') ↔ _
 refine ⟨fun ⟨L, hf, hL⟩ => hf ▸ ?_, fun ⟨k, hk⟩ => ?_⟩
 · clear hf; induction L with
   | nil => exact ⟨0, mem_singleton_self []⟩
   | cons b L ih =>
     obtain ⟨k, hk⟩ := ih fun x hx => hL x (aD _ hx)
     obtain ⟨r0, hr0, h0⟩ := (xP _ b).mp (hL b aC); obtain ⟨b', hb', rfl⟩ := aF.mp hr0
     rw [uW] at h0; change b = b' at h0; subst h0
     exact ⟨k + 1, aQ.mpr ⟨b, hb', aF.mpr ⟨_, hk, rfl⟩⟩⟩
 · have hgo : ∀ j u, u ∈ gW B j → ∃ L : List (List (Fin n)), u = L.flatten ∧
    ∀ y ∈ L, y ∈ (uC (B.map vQ)).matches' := fun j => by
    induction j with
    | zero => intro u hu; rw [bC.mp hu]; exact ⟨[], rfl, fun _ h => (bK h).elim⟩
    | succ j ih =>
      intro u hu; obtain ⟨b, hb, v, hv, rfl⟩ := by
       simpa only [gW, mem_flatMap, List.mem_map] using hu
      obtain ⟨L, rfl, hL⟩ := ih v hv
      exact ⟨b :: L, rfl, fun x hx => (aE.mp hx).elim
       (fun e => (xP _ x).mpr ⟨vQ b, aF.mpr ⟨b, hb, rfl⟩,
        by rw [uW, e]; rfl⟩) (hL x)⟩
   exact hgo k w hk
private theorem xG {n M k : ℕ} {B : List (List (Fin n))} (hl : ∀ b ∈ B, b.length = M)
    {w : List (Fin n)} (hw : w ∈ gW B k) : w.length = k * M := by
 induction k generalizing w with
 | zero => simp [List.mem_singleton.mp hw]
 | succ k ih =>
   obtain ⟨b, hb, u, hu, rfl⟩ := by
    simpa only [gW, mem_flatMap, List.mem_map] using hw
   rw [cQ, hl b hb, ih hu, dT, cT]
private theorem wP {n M : ℕ} (hM : 0 < M) {B : List (List (Fin n))} (nD : B.Nodup)
    (hl : ∀ b ∈ B, b.length = M) (N : ℕ) :
    langCountLen (vN B) N = if N % M = 0 then B.length ^ (N / M) else 0 := by
 by_cases hr : N % M = 0
 · rw [if_pos hr]; obtain ⟨h1, h2, _⟩ := eC4 nD hl (N / M); rw [← h2]; refine kC h1 fun w =>
    ⟨fun hw => ⟨by rw [xG hl hw, fP, Nat.mul_div_cancel'
     (Nat.dvd_of_mod_eq_zero hr)], (sY B w).mpr ⟨N / M, hw⟩⟩,
     fun ⟨h0, hw⟩ => ?_⟩
   obtain ⟨k, hk⟩ := (sY B w).mp hw; have : k = N / M := by
    have := (xG hl hk).symm.trans h0; rw [← this, Nat.mul_div_cancel _ hM]
   exact this ▸ hk
 · rw [if_neg hr]; refine kC .nil fun w => ⟨fun h => (bK h).elim, fun ⟨h0, hw⟩ => ?_⟩
   obtain ⟨k, hk⟩ := (sY B w).mp hw; exact (hr (by rw [← h0, xG hl hk, mul_mod_left])).elim
private theorem yJ {n : ℕ} : ∀ u : List (Fin n), u <+ (aR u.length (finRange n)).flatten
  | [] => .slnil
  | a :: u => (singleton_sublist.mpr (jA a)).append (yJ u)
private theorem wX {n M : ℕ} (hM : 0 < M) {B : List (List (Fin n))}
    (hBne : B ≠ []) (hl : ∀ b ∈ B, b.length = M)
    (hlb : ∀ (c : Fin n), ∀ b ∈ B, c ∈ b) : subwordOrdinal (vN B) = ω := by
 let z := finRange n
 let rec h1 : ∀ ys : List (Fin n), ∀ m u, u ∈ gW B (ys.length + m) →
  ∃ v ∈ gW B m, ∃ p, u = p ++ v ∧ ys <+ p
  | [], _, u, hu => ⟨u, by simpa using hu, [], rfl, .slnil⟩
  | c :: ys, m, u, hu => by
    rw [bV, Nat.succ_add] at hu; obtain ⟨b, hb, t, ht, rfl⟩ := by simpa [gW] using hu
    obtain ⟨v, hv, p, rfl, hp⟩ := h1 ys m t ht
    exact ⟨v, hv, b ++ p, (aJ ..).symm, (singleton_sublist.mpr (hlb c b hb)).append hp⟩
 let rec hE : ∀ k m u, u ∈ gW B (k * n + m) → (aR k z).flatten <+ u
  | 0, _, _, _ => fF _
  | k + 1, m, u, hu => by
    have hz : z.length = n := by simp [z]
    have hu' : u ∈ gW B (z.length + (k * n + m)) := by rwa [hz, ← jW, cT n (k * n), ← dT]
    clear hu; rename' hu' => hu
    obtain ⟨v, hv, _, rfl, hp⟩ := h1 z _ u hu; exact hp.append (hE k m v hv)
 refine aS (gD fun x _ => ?_) ?_
 · let S := (range (x.length * n)).flatMap (gW B)
   let rec fN : ∀ xs : List (List (Fin n)), subwordOrdinal { u | u ∈ xs } < ω ^ (1 : Ordinal)
    | [] => by simp [subwordOrdinal_empty, omega0_pos]
    | y :: ys => ((oE (L₂ := {y} ∪ { u | u ∈ ys }) fun _ => aE.mp).trans
       (oF _ _)).trans_lt
       (eD (by simp [subwordOrdinal_singleton, one_lt_omega0]) (fN ys))
   refine (subwordOrdinal_mono (L₁ := notAbove (vN B) x) (L₂ :=
     { u | u ∈ S }) fun u ⟨hu, hnu⟩ => ?_).trans_lt (by simpa using fN S)
   obtain ⟨j, hj⟩ := (sY B u).mp hu
   exact aQ.mpr ⟨j, aM.mpr (fB fun gE => hnu ((yJ x).trans
    (hE x.length (j - x.length * n) u (by rwa [add_sub_of_le gE])))), hj⟩
 · obtain ⟨b, hb⟩ := fX _ hBne; let g x := (zS x).choose
   refine nC ω (fun x => (aR (g x) b).flatten)
    (fun x => (sY B _).mpr ⟨g x, by generalize g x = k; induction k with
     | zero => exact mem_singleton_self []
     | succ _ ik => exact aQ.mpr ⟨b, hb, aF.mpr ⟨_, ik, rfl⟩⟩⟩) fun x y hxy hs => ?_
   have hg : g x < g y := iB (α := Ordinal).mp (by
    rw [(zS x).choose_spec, (zS y).choose_spec]; exact (typein _).map_rel_iff.mpr hxy)
   have lE := hs.length_le; dsimp only [aR] at lE
   simp only [length_flatten, map_replicate, hl b hb, sum_replicate_nat] at lE
   exact not_lt_of_ge lE (Nat.mul_lt_mul_of_pos_right hg hM)

theorem comment1_equinumerous_gap (n : ℕ) (hn : 2 ≤ n) :
    ∃ (σ1 σ2 : Type) (_ : Fintype σ1) (_ : Fintype σ2) (M1 : DFA (Fin n) σ1) (M2 : DFA (Fin n) σ2),
      (∀ N : ℕ, langCountLen (M1.accepts : Set (List (Fin n))) N =
        langCountLen (M2.accepts : Set (List (Fin n))) N) ∧
      subwordOrdinal (M1.accepts : Set (List (Fin n))) = ω ∧
      subwordOrdinal (M2.accepts : Set (List (Fin n))) = ω ^ (ω ^ ((n - 1 : ℕ) : Ordinal)) := by
 have h3 : 0 < n := by omega
 let z := finRange n; let B2 := z.map (aR n)
 let B1 := z.map fun i => z.map fun j => (⟨(i.1 + j.1) % n, mod_lt _ h3⟩ : Fin n)
 have h1d : B1.Nodup := (nodup_finRange n).map fun i j h => by
   have h0 := congrArg (·[0]?) h
   rw [getElem?_map, getElem?_map, aK (show 0 < (finRange n).length by simpa using h3)] at h0
   simp only [Option.map_some, Option.some.injEq, getElem_finRange, Fin.val_cast,
     Nat.add_zero, Fin.ext_iff] at h0
   exact Fin.ext (by rwa [mod_eq_of_lt i.2, mod_eq_of_lt j.2] at h0)
 have h2d : B2.Nodup := (jD n).map fun i j h => by
  have h0 := congrArg (·[0]?) h; rwa [getElem?_replicate, if_pos h3, getElem?_replicate,
    if_pos h3, Option.some.injEq] at h0
 have h4 : ∀ b ∈ B1, b.length = n := fun _ h => by obtain ⟨_, _, rfl⟩ := mem_map.mp h; simp [z]
 have h2l : ∀ b ∈ B2, b.length = n := fun _ h => by obtain ⟨_, _, rfl⟩ := mem_map.mp h; simp
 obtain ⟨σ1, s1, M1, h1⟩ := qX (uC (B1.map vQ)).star
 obtain ⟨σ2, s2, M2, h2⟩ := qX (uC (B2.map vQ)).star
 refine ⟨σ1, σ2, s1, s2, M1, M2, fun N => ?_, h1 ▸ wX h3
  (ne_nil_of_length_pos (by simp [B1, z, h3])) h4 fun c _ hb => ?_, h2 ▸ ?_⟩
 · rw [h1, h2]; change langCountLen (vN B1) N = langCountLen (vN B2) N
   simp [wP h3 h1d h4, wP h3 h2d h2l, B1, B2]
 · obtain ⟨i, _, rfl⟩ := aF.mp hb
   exact aF.mpr ⟨⟨(c.1 + n - i.1) % n, mod_lt _ h3⟩, jA _, Fin.ext (by
    dsimp; rw [add_mod_mod, show i.1 + (c.1 + n - i.1) = c.1 + n by
      omega, add_mod_right, mod_eq_of_lt c.2])⟩
 · have hu : subwordOrdinal (univ : Set (List (Fin n))) = ω ^ (ω ^ ((n - 1 : ℕ) : Ordinal)) := by
    simpa [Fintype.card_fin, show n ≠ 0 by omega] using subwordOrdinal_univ (Fin n)
   exact aS ((oE (subset_univ _)).trans_eq hu)
    (hu ▸ uE (fun w => (w.map (aR n)).flatten)
     (fun w _ => (sY B2 _).mpr ⟨w.length, by clear * -; induction w with
      | nil => exact mem_singleton_self []
      | cons a _ ih => exact aQ.mpr ⟨_, cU (jA a), cU ih⟩⟩)
     fun hs => yX (P := []) (S := []) (by simpa) (by simpa using hs))

theorem comment1_growth_near_full (n : ℕ) (hn : 2 ≤ n) (p q : ℕ) (hq : 0 < q) (hp : p < n * q) :
    ∃ (M : ℕ) (σ : Type) (_ : Fintype σ) (D : DFA (Fin n) σ),
      n ≤ M ∧ subwordOrdinal (D.accepts : Set (List (Fin n))) = ω ∧
      ∀ k : ℕ,
        1 ≤ k → p ^ (k * M) < q ^ (k * M) * langCountLen (D.accepts : Set (List (Fin n))) (k * M) :=
         by
 obtain ⟨m, hm⟩ : ∃ m, p ^ (m + n) < q ^ (m + n) * n ^ m := by
  rcases eq_or_ne p 0 with rfl | hp0
  · exact ⟨1, by rw [Nat.zero_pow (by omega)]; exact jY (Nat.pow_pos hq) (Nat.pow_pos (by omega))⟩
  · let rec h0 : ∀ k, p ^ k * (p + k) ≤ (p + 1) ^ (k + 1)
     | 0 => by simp
     | k + 1 => by
       change _ ≤ (p + 1) ^ (k + 1) * (p + 1); rw [Nat.mul_add ((p + 1) ^ _), Nat.mul_one]
       have e1 : p ^ (k + 1) * (p + (k + 1)) = p ^ k * (p + k) * p + p ^ (k + 1) := by
        rw [fQ, Nat.mul_right_comm (p ^ k) p, show p + (k + 1) = (p + k) + 1 by omega,
         Nat.mul_add (p ^ k), Nat.mul_one, jX]
       exact e1.trans_le (nal (iH p (h0 k)) (Nat.pow_le_pow_left (le_succ p) _))
    let k := p ^ (n + 1); refine ⟨k + 1, ?_⟩
    calc p ^ (k + 1 + n) = p ^ k * k := by rw [show k + 1 + n = k + (n + 1) by omega, Nat.pow_add]
      _ < p ^ k * (p + k) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))
      _ ≤ (n * q) ^ (k + 1) * q ^ n := ((h0 k).trans (Nat.pow_le_pow_left hp _)).trans
       (fR _ (Nat.pow_pos hq))
      _ = q ^ (k + 1 + n) * n ^ (k + 1) := by
       rw [Nat.mul_pow, Nat.pow_add q (k + 1) n, fZ, fP (n ^ (k + 1)), fZ]
 let M := m + n; let B := (finWords n m).map (· ++ finRange n); have fW := kQ n m
 have hBd : B.Nodup := fW.1.map fun _ _ h => aij h rfl
 have bL : ∀ b ∈ B, b.length = M := fun _ h => by
   obtain ⟨u, hu, rfl⟩ := mem_map.mp h; simp [M, (fW.2.2 u).mp hu]
 obtain ⟨σ, hσ, D, hD⟩ := qX (uC (B.map vQ)).star
 refine ⟨M, σ, hσ, D, by omega, hD ▸ wX (by omega)
  (jQ (by rw [length_map, fW.2.1]; exact Nat.pow_pos (by omega))) bL (fun c _ hb => by
    obtain ⟨_, _, rfl⟩ := aF.mp hb; exact iV _ (jA c)), fun k hk => ?_⟩
 rw [hD]; change p ^ (k * M) < q ^ (k * M) * langCountLen (vN B) (k * M)
 rw [wP (by omega) hBd bL, if_pos (mul_mod_left k M), Nat.mul_div_cancel _ (by omega),
  show B.length = n ^ m by
    simp [B, fW.2.1], Nat.mul_comm k M, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
 exact Nat.pow_lt_pow_left hm (by omega)

theorem comment1_full_growth_forces_top {n : ℕ} (hn : 1 ≤ n) {σ : Type} [Finite σ]
    (D : DFA (Fin n) σ) :
    ((∀ w : List (Fin n), ∃ u v, u ++ w ++ v ∈ (D.accepts : Set (List (Fin n)))) →
      subwordOrdinal (D.accepts : Set (List (Fin n))) = ω ^ ω ^ ((n - 1 : ℕ) : Ordinal)) ∧
    ((∀ m : ℕ, 1 ≤ m → ¬ ∀ k : ℕ,
        langCountLen (D.accepts : Set (List (Fin n))) (k * m) ≤ (n ^ m - 1) ^ k) →
      subwordOrdinal (D.accepts : Set (List (Fin n))) = ω ^ ω ^ ((n - 1 : ℕ) : Ordinal)) := by
 classical
 cases nonempty_fintype σ
 have h1 (hf : ∀ w : List (Fin n), ∃ u v, u ++ w ++ v ∈ (D.accepts : Set (List (Fin n)))) :
  subwordOrdinal (D.accepts : Set (List (Fin n))) = ω ^ ω ^ ((n - 1 : ℕ) : Ordinal) := by
  have hu : subwordOrdinal (univ : Set (List (Fin n))) = ω ^ ω ^ ((n - 1 : ℕ) : Ordinal) := by
   simpa [show n ≠ 0 by omega] using subwordOrdinal_univ (Fin n)
  refine aS ((oE (subset_univ _)).trans_eq hu) ?_
  let Rch (s t : σ) := ∃ w, D.evalFrom s w = t
  let rc (s : σ) := (Finset.univ.filter (Rch s)).card
  let pot (W : List (Fin n)) := Finset.univ.sum fun s => rc (D.evalFrom s W)
  have h0 : ∀ k W, pot W ≤ k → ∃ s, (∃ p, D.evalFrom D.start p = s) ∧
   (∃ q, D.evalFrom s q ∈ D.accept) ∧ ∀ w, Rch (D.evalFrom s w) s := fun k => by
   induction k using Nat.strongRecOn with
   | ind k ik =>
     intro W hk; by_cases hx : ∃ s0 w, ¬ Rch (D.evalFrom (D.evalFrom s0 W) w) (D.evalFrom s0 W)
     · obtain ⟨s0, w, hnr⟩ := hx
       have sU (s : σ) : Finset.univ.filter (Rch (D.evalFrom s (W ++ w))) ⊆
        Finset.univ.filter (Rch (D.evalFrom s W)) := fun _ h =>
        let ⟨z, e⟩ := (Finset.mem_filter.mp h).2
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, w ++ z, by simpa [DFA.evalFrom] using e⟩
       have hs0 : (Finset.univ.filter fun t =>
         ∃ z, D.evalFrom (D.evalFrom s0 (W ++ w)) z = t).card <
        (Finset.univ.filter fun t => ∃ z, D.evalFrom (D.evalFrom s0 W) z = t).card :=
        Finset.card_lt_card ⟨sU s0, fun h => hnr (let ⟨z, e⟩ :=
         (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, [], rfl⟩))).2
         ⟨z, by simpa [DFA.evalFrom] using e⟩)⟩
       have lT : pot (W ++ w) < pot W := by
        dsimp only [pot]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s0),
         ← Finset.add_sum_erase Finset.univ (fun s => (Finset.univ.filter fun t =>
           ∃ z, D.evalFrom (D.evalFrom s W) z = t).card) (Finset.mem_univ s0)]
        exact Nat.add_lt_add_of_lt_of_le hs0 (by
          generalize (Finset.univ.erase s0) = T; exact Finset.induction_on T le_rfl fun x S hx ih =>
           by simp only [Finset.sum_insert hx]; exact nal (fcl (sU x)) ih)
       exact ik _ (lT.trans_le hk) (W ++ w) le_rfl
     · obtain ⟨u, v, uv⟩ := hf W
       exact ⟨D.evalFrom (D.evalFrom D.start u) W, ⟨u ++ W, by simp [DFA.evalFrom]⟩,
        ⟨v, by change D.evalFrom D.start _ ∈ D.accept at uv; simpa [DFA.evalFrom] using uv⟩,
        fun w => of_not_not fun h => hx ⟨_, w, h⟩⟩
  obtain ⟨s, ⟨p, hp⟩, ⟨q, hq⟩, hret⟩ := h0 (pot []) [] le_rfl
  let zOf (t : σ) := (hret [] |> fun _ => if h : Rch t s then h.choose else [])
  let M := p.length + Finset.univ.sup (fun t => (zOf t).length) + q.length
  let f (w : List (Fin n)) := (w.map (aR (M + 1))).flatten
  refine hu ▸ uE (fun w => p ++ f w ++ (zOf (D.evalFrom s (f w)) ++ q))
   (fun w _ => by
    have hz : D.evalFrom (D.evalFrom s (f w)) (zOf (D.evalFrom s (f w))) = s := by
     simp only [zOf, dif_pos (hret (f w))]; exact (hret (f w)).choose_spec
    change D.evalFrom D.start _ ∈ D.accept; simp only [DFA.evalFrom, fV] at hp hz hq ⊢; rwa [hp,
      hz])
   fun {y x} hs => yX (P := p) (S := zOf (D.evalFrom s (f x)) ++ q)
    (by have : (zOf (D.evalFrom s (f x))).length ≤ Finset.univ.sup fun t => (zOf t).length :=
         Finset.le_sup (f := fun t => (zOf t).length) (Finset.mem_univ _)
        simp only [cQ]; omega)
    ((dF p _).trans ((jT ..).trans hs))
 refine ⟨h1, fun h2 => h1 fun w => of_not_not fun nO => ?_⟩
 rcases eq_or_ne w [] with rfl | nE
 · exact h2 1 le_rfl fun k => by
    rw [kC (L := (D.accepts : Set (List (Fin n)))) (N := k * 1) (xs :=
      []) .nil fun x => ⟨fun h => (bK h).elim,
     fun ⟨_, h⟩ => (nO ⟨x, [], by simp only [jJ]; exact h⟩).elim⟩]; exact bX _
 · let m := w.length; refine h2 m (lpo nE) fun k => ?_
   let B := (finWords n m).filter (· != w); have fw := kQ n m
   have bW : ∀ j u, u.length = j * m → (∀ p s, p ++ w ++ s ≠ u) → u ∈ gW B j := fun j => by
    induction j with
    | zero => exact fun u l _ => by simp [eq_nil_of_length_eq_zero (by simpa using l), gW]
    | succ j ij =>
      intro u l nu; rw [dT] at l
      exact aQ.mpr ⟨u.take m, aA.mpr ⟨(fw.2.2 _).mpr (length_take_of_le (by omega)),
       bne_iff_ne.mpr fun e => nu [] (u.drop m) (by simpa [e] using take_append_drop m u)⟩,
       mem_map.mpr ⟨u.drop m, ij _ (by simp [l]) fun p s e =>
        nu (u.take m ++ p) s (by simp [append_assoc, e]), take_append_drop m u⟩⟩
   have bL : ∀ j, (gW B j).length = B.length ^ j := fun j => by
    induction j with | zero => rfl | succ j ij =>
     simp [gW, length_flatMap, ij, Nat.pow_succ, Nat.mul_comm]
   have nD (j : ℕ) : (gW B j).Nodup := by
    induction j with
    | zero => exact dV []
    | succ j ij => exact nN (fun b _ =>
       ij.map (append_right_injective b)) (Pairwise.imp_of_mem (fun {b1 b2} m1 m2 ne _ x1 x2 => by
       obtain ⟨_, _, rfl⟩ := aF.mp x1; obtain ⟨_, _, e⟩ := aF.mp x2
       exact ne (append_inj_left e.symm (((fw.2.2 _).mp (aA.mp m1).1).trans
        ((fw.2.2 _).mp (aA.mp m2).1).symm))) (fw.1.filter _))
   calc langCountLen (D.accepts : Set _) (k * m) ≤ (gW B k).length :=
      (((kQ n (k * m)).1.filter _).length_le_of_subset fun u hu => by
       obtain ⟨m1, m2⟩ := aA.mp hu
       exact bW k u (((kQ n (k * m)).2.2 u).mp m1) fun p s e =>
        nO ⟨p, s, e ▸ (by split_ifs at m2 with hm; exact hm)⟩)
     _ = (n ^ m - 1) ^ k := by rw [bL, xV fw.1 ((fw.2.2 w).mpr rfl), fw.2.1]
private def qY (y : List ℕ) (m : ℕ) : List ℕ := (aR m y).flatten
private def sV (x0 : List ℕ) (ps : List (List ℕ × List ℕ)) (gs : List ℕ) : List ℕ :=
 x0 ++ (zipWith (fun p g => qY p.1 g ++ p.2) ps gs).flatten
private theorem vS (y : List ℕ) (m : ℕ) : (qY y m).length = m * y.length := by
 simp [qY]
private theorem xU (x0 : List ℕ) (ps : List (List ℕ × List ℕ)) (gs : List ℕ) (r : ℕ)
    (hg : gs.length = ps.length) (hr : r < ps.length) :
    sV x0 ps gs = sV x0 (ps.take r) (gs.take r) ++ qY ps[r].1 (gs[r]'(hg ▸ hr)) ++
      sV ps[r].2 (ps.drop (r + 1)) (gs.drop (r + 1)) := by
 have h1 : zipWith (fun p g => qY p.1 g ++ p.2) ps gs =
  zipWith (fun p g => qY p.1 g ++ p.2) (ps.take r) (gs.take r) ++
  (qY ps[r].1 (gs[r]'(hg ▸ hr)) ++ ps[r].2) ::
  zipWith (fun p g => qY p.1 g ++ p.2) (ps.drop (r + 1)) (gs.drop (r + 1)) := by
  have hps := (fJ r ps).symm.trans (aH (ps.take r ++ ·) (dP hr))
  have hgs := (fJ r gs).symm.trans (aH (gs.take r ++ ·) (dP (hg ▸ hr)))
  conv_lhs => rw [hps, hgs]
  rw [zipWith_append (by simp [hg]), zipWith_cons_cons]
 simp [sV, h1, append_assoc]
private def zB (A : List ℕ) (T : ℕ) : List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], p, c => (p, c)
  | a :: w, p, c => if natMem a A then zB A T w (p + 1) (c + 1)
     else if T ≤ c then (p, c) else zB A T w (p + 1) 0
private def vC (A : List ℕ) : List ℕ → ℕ → ℕ
  | [], c => c
  | a :: w, c => vC A w (if natMem a A then c + 1 else 0)
private theorem qU {A : List ℕ} {T : ℕ} : ∀ (u v : List ℕ) (p c : ℕ), c + u.length < T →
    vC A u c ≤ c + u.length ∧ zB A T (u ++ v) p c = zB A T v (p + u.length) (vC A u c)
  | [], _, p, c, _ => ⟨le_rfl, by simp [vC]⟩
  | a :: u, v, p, c, h => by
    have hl : c + (u.length + 1) < T := h; have c1 : (c + 1) + u.length < T := by omega
    have hc0 : 0 + u.length < T := by omega
    have hnc : ¬ T ≤ c := by omega
    simp only [iE, zB, vC, bV]; by_cases hm : natMem a A = true
    · simp only [hm, ↓reduceIte]; obtain ⟨h1, h2⟩ := qU u v (p + 1) (c + 1) c1
      exact ⟨h1.trans (le_of_eq (by omega)), h2.trans (by congr 1; omega)⟩
    · simp only [hm, aZ, ↓reduceIte, if_neg hnc]; obtain ⟨h1, h2⟩ := qU u v (p + 1) 0 hc0
      exact ⟨h1.trans (by omega), h2.trans (by congr 1; omega)⟩
private theorem zK {A : List ℕ} : ∀ (u : List ℕ) (c : ℕ), (∃ b ∈ u, b ∉ A) → vC A u c < u.length
  | a :: u, c, h => by
    by_cases h2 : ∃ b ∈ u, b ∉ A
    · exact (zK u _ h2).trans (fK _)
    · obtain ⟨b, hb, h1⟩ := h; obtain rfl : b = a := (aE.mp hb).resolve_right fun m => h2 ⟨b, m, h1⟩
      have h0 : ∀ w d, vC A w d ≤ d + w.length := fun w => by
       induction w with | nil => exact fun _ => le_rfl | cons x w iw =>
        intro d; simp only [vC, bV]; by_cases h : natMem x A = true <;> simp only [h, aZ,
          ↓reduceIte] <;> [have := iw (d + 1); have := iw 0] <;> omega
      simp only [vC, bG.mpr (mt eH.mp h1), aZ, ↓reduceIte, bV]; have := h0 u 0; omega
private theorem eG0 (A : List ℕ) {M : ℕ} (x0 : List ℕ) (h3 : x0.length ≤ M) :
    ∀ (ps : List (List ℕ × List ℕ)) (gs : List ℕ), gs.length = ps.length →
      (∀ p ∈ ps, p.1.length ≤ M ∧ p.2.length ≤ M ∧ ∃ b ∈ p.1, b ∉ A) → (∀ g ∈ gs, 1 ≤ g) →
      ∃ c0 ≤ 2 * M, c0 = ps.foldl (fun _ p => vC A p.2 (vC A p.1 0)) (vC A x0 0) ∧
        ∀ v, zB A (5 * M) (sV x0 ps gs ++ v) 0 0 =
          zB A (5 * M) v (sV x0 ps gs).length c0 := by
 have hM (h : 0 = M) (u : List ℕ) (hu : u.length ≤ M) : u = [] := dD (by omega)
 have hit {y : List ℕ} (hy : y.length ≤ M) (hb : ∃ b ∈ y, b ∉ A) :
  ∀ g, 1 ≤ g → ∀ v p c, c ≤ 2 * M →
   zB A (5 * M) (qY y g ++ v) p c = zB A (5 * M) v (p + g * y.length) (vC A y 0) := by
  have h4 : 1 ≤ M := by obtain ⟨_, m, _⟩ := hb; have := length_pos_of_mem m; omega
  have htb := zK y 0 hb
  intro g; induction g with
  | zero => intro h; omega
  | succ g ig =>
    intro _ v p c hc; cases g with
    | zero =>
      simpa [qY, Nat.one_mul, zK y c hb |> fun _ => rfl] using
       (show ∀ d, vC A y d = vC A y 0 from by
        clear ig hc htb hy c; induction y with
        | nil => intro _; obtain ⟨_, m, _⟩ := hb; cases m
        | cons a ys iy =>
          intro d; simp only [vC]; by_cases h2 : ∃ b ∈ ys, b ∉ A
          · exact (iy h2 (if natMem a A = true then d + 1 else 0)).trans (iy h2 (if natMem a A =
             true then 1 else 0)).symm
          · obtain ⟨b, m, hn⟩ := hb; obtain rfl := (aE.mp m).resolve_right fun x => h2 ⟨b, x, hn⟩
            simp [Bool.eq_false_iff.mpr (mt eH.mp hn)]) c ▸
       (qU y v p c (by omega)).2
    | succ g =>
      rw [show qY y (g + 1 + 1) = y ++ qY y (g + 1) by simp [qY, replicate_succ], append_assoc]
      have h1 := (qU (A := A) (T := 5 * M) y (qY y (g + 1) ++ v) p c (by omega)).2
      have htc := zK y c hb
      rw [h1, ig (Nat.succ_pos g) v _ _ (by omega)]; congr 1; simp [Nat.succ_mul]; omega
 intro ps; induction ps with
 | nil =>
   intro gs _ _ _; rcases fD (bX M) with h0 | h4
   · exact ⟨0, by omega, by simp [hM h0 x0 h3, vC], fun v => by simp [sV, hM h0 x0 h3]⟩
   · obtain ⟨h1, _⟩ := qU (A := A) (T := 5 * M) x0 [] 0 0 (by omega)
     exact ⟨vC A x0 0, by omega, rfl, fun v => by simpa [sV] using (qU x0 v 0 0 (by omega)).2⟩
 | cons pr ps ih =>
   rcases pr with ⟨y, x⟩
   intro gs hg h5 hgs; have h1 := h5 (y, x) aC
   have h4 : 1 ≤ M := by obtain ⟨_, m, _⟩ := h1.2.2; have := length_pos_of_mem m; omega
   clear ih; have hgo : ∀ (qs : List (List ℕ × List ℕ)) (hs : List ℕ) (p c : ℕ),
    hs.length = qs.length → c ≤ 2 * M →
    (∀ q ∈ qs, q.1.length ≤ M ∧ q.2.length ≤ M ∧ ∃ b ∈ q.1, b ∉ A) → (∀ g ∈ hs, 1 ≤ g) →
    let cf := qs.foldl (fun _ q => vC A q.2 (vC A q.1 0)) c
    cf ≤ 2 * M ∧ ∀ v, zB A (5 * M) ((zipWith (fun q g => qY q.1 g ++ q.2) qs hs).flatten ++ v) p c =
     zB A (5 * M) v (p + (zipWith (fun q g => qY q.1 g ++ q.2) qs hs).flatten.length) cf := by
    intro qs; induction qs with
    | nil => exact fun _ _ _ _ hc _ _ => ⟨hc, fun _ => by simp [zipWith]⟩
    | cons q qs iq =>
      intro hs p c hl hc hq hg'; rcases hs with _ | ⟨g, hs⟩; · cases hl
      obtain ⟨hy, hx, hb⟩ := hq q aC; have hty := zK q.1 0 hb
      obtain ⟨htx, _⟩ := qU (A := A) (T := 5 * M) q.2 [] 0 (vC A q.1 0) (by omega)
      obtain ⟨cF, tL⟩ := iq hs (p + g * q.1.length + q.2.length) (vC A q.2 (vC A q.1 0))
       (Nat.succ.inj hl) (by omega) (fun r m => hq r (aD _ m))
       (fun d m => hg' d (aD _ m))
      refine ⟨cF, fun v => ?_⟩
      simp only [zipWith_cons_cons, flatten_cons, aJ]; rw [hit hy hb g (hg' g aC) _ p c hc,
       (qU q.2 _ _ (vC A q.1 0) (by omega)).2, tL v]
      simp [vS, Nat.add_assoc]
   obtain ⟨hc0, _⟩ := qU (A := A) (T := 5 * M) x0 [] 0 0 (by omega)
   obtain ⟨cF, fL⟩ := hgo ((y, x) :: ps) gs x0.length (vC A x0 0) hg (by omega) h5 hgs
   exact ⟨_, cF, rfl, fun v => by
    simp only [sV, aJ, cQ]; rw [(qU x0 _ 0 0 (by omega)).2, Nat.zero_add]; exact fL v⟩
private theorem eF7 {M : ℕ} (hM : 1 ≤ M) :
    ∀ (k : ℕ) (x0 : List ℕ) (ps : List (List ℕ × List ℕ)), ps.length = k → x0.length ≤ M →
      (∀ p ∈ ps, 1 ≤ p.1.length ∧ p.1.length ≤ M ∧ p.2.length ≤ M) →
      (∀ i (hi : i + 1 < ps.length), (∀ a, a ∈ ps[i].1 ↔ a ∈ ps[i + 1].1) →
        ∃ b ∈ ps[i].2, b ∉ ps[i].1) →
      ∀ t1 t2 : List ℕ, t1.length = k → t2.length = k → sV x0 ps (t1.map fun t => 5 * M * (t + 1)) =
        sV x0 ps (t2.map fun t => 5 * M * (t + 1)) → t1 = t2 := by
 intro k; induction k using Nat.strongRecOn with
 | ind k ih =>
   intro x0 ps pL g3 h5 sE t1 t2 h0 h3 eQ
   rcases k with _ | k
   · rw [dD h0, dD h3]
   · let S := 5 * M; let f (t : ℕ) := S * (t + 1)
     let sz (i : ℕ) := if h : i < ps.length then ps[i].1.toFinset.card else 0
     have mN : ∀ m, 1 ≤ m → m ≤ k + 1 → ∃ r < m,
      (∀ j < m, sz r ≤ sz j) ∧ ∀ j < r, sz r < sz j := fun m => by
      induction m with
      | zero => intro h; omega
      | succ m im =>
        intro _ hm; rcases m with _ | m
        · exact ⟨0, Nat.zero_lt_one, ⟨(fun j h => by cases Nat.lt_one_iff.mp h; exact le_rfl),
            fun _ h => (not_lt_zero _ h).elim⟩⟩
        · obtain ⟨r, hr, h1, h2⟩ := im (bM m) (le_of_lt hm)
          exact if h : sz (m + 1) < sz r then ⟨m + 1, fK _,
           fun j hj => (fD (cH.mp hj)).elim (· ▸ le_rfl) fun l => (h.trans_le (h1 j l)).le,
           fun j hj => h.trans_le (h1 j hj)⟩
           else ⟨r, lt_succ_of_lt hr, fun j hj =>
            (fD (cH.mp hj)).elim (fun e => by subst e; omega) (h1 j), h2⟩
     obtain ⟨r, hr, mR, hlr⟩ := mN (k + 1) (bM k) le_rfl; have h4 : r < ps.length := pL ▸ hr
     let yr := ps[r].1; have yR := h5 ps[r] (bP h4)
     have h6 (p : List ℕ × List ℕ) (hp : p ∈ ps.take r) :
      p.1.length ≤ M ∧ p.2.length ≤ M ∧ ∃ b ∈ p.1, b ∉ yr := by
      obtain ⟨j, hj, rfl⟩ := getElem_of_mem hp; simp only [getElem_take]
      have hjr : j < r := by simp [pL] at hj; omega
      have h7 : j < ps.length := by omega
      refine ⟨(h5 _ (bP h7)).2.1, (h5 _ (bP h7)).2.2, ?_⟩
      by_contra nO
      have lE : sz j ≤ sz r := by
       simp only [sz, dif_pos h7, dif_pos h4]
       exact fcl fun a ha => dE.mpr
        (dX fun hn => nO ⟨a, dE.mp ha, hn⟩)
      exact bJ lE (hlr j hjr)
     let c0 := (ps.take r).foldl (fun _ p => vC yr p.2 (vC yr p.1 0)) (vC yr x0 0)
     have eV (ts : List ℕ) (ht : ts.length = k + 1) :
      let gs := ts.map f
      let U := sV x0 (ps.take r) (gs.take r)
      let q := zB yr S (sV x0 ps gs) 0 0
      q.1 + c0 = U.length + q.2 ∧ q.2 / (S * yr.length) = ts[r]'(ht ▸ hr) + 1 := by
      intro gs U q; have gL : gs.length = ps.length := by simp [gs, ht, pL]
      obtain ⟨c0', hc0, hce, h8⟩ := eG0 yr x0 g3 (ps.take r) (gs.take r) (by simp [gL])
       h6 fun g m => by obtain ⟨t, _, rfl⟩ := aF.mp (fC m); exact jY (by omega) (bM t)
      have h9 : c0 = c0' := hce.symm
      let Y := qY yr (f (ts[r]'(ht ▸ hr)))
      let V := sV ps[r].2 (ps.drop (r + 1)) (gs.drop (r + 1))
      have hrg : ∀ w v p c, (∀ a ∈ w,
        a ∈ yr) → zB yr S (w ++ v) p c = zB yr S v (p + w.length) (c + w.length) := by
       intro w; induction w with
       | nil => exact fun _ _ _ _ => by simp
       | cons a w iw => intro v p c ha; simp only [iE, zB, eH.mpr (ha a aC),
          ↓reduceIte, iw v (p + 1) (c + 1) fun b m => ha b (aD _ m), bV]; congr 1 <;> omega
      have sT : ∀ u v p c, S ≤ c → (∃ b ∈ u, b ∉ yr) ∨ v = [] →
       ∃ d ≤ u.length, zB yr S (u ++ v) p c = (p + d, c + d) := by
       intro u; induction u with
       | nil => intro v p c _ h; exact h.elim (fun ⟨_, m, _⟩ => (bK m).elim) fun e => ⟨0, bX _, by
          subst e; rfl⟩
       | cons a u iu =>
         intro v p c hc hv; simp only [iE, zB]; by_cases ha : a ∈ yr
         · rw [if_pos (eH.mpr ha)]; obtain ⟨d, hd, he⟩ := iu v (p + 1) (c + 1) (by omega)
            (hv.imp_left fun ⟨b, m, hn⟩ => ⟨b, (aE.mp m).resolve_left fun e => hn (e ▸ ha), hn⟩)
           exact ⟨d + 1, succ_le_succ hd, by rw [he]; congr 1 <;> omega⟩
         · rw [if_neg (fun h => ha (eH.mp h)), if_pos hc]; exact ⟨0, bX _, rfl⟩
      obtain ⟨u, v, hVu, hul, huv⟩ : ∃ u v, V = u ++ v ∧ u.length ≤ 2 * M ∧ ((∃ b ∈ u,
        b ∉ yr) ∨ v = []) := by
       by_cases r1 : r + 1 < ps.length
       · have g0 := xU ps[r].2 (ps.drop (r + 1)) (gs.drop (r + 1)) 0 (by simp [gL]) (by simp; omega)
         have g1 : 1 ≤ gs[r + 1]'(gL ▸ r1) := by
           dsimp only [gs, f]; rw [getElem_map]; exact Nat.mul_pos (by omega) (bM _)
         have g2 : qY ps[r + 1].1 (gs[r + 1]'(gL ▸ r1)) =
          ps[r + 1].1 ++ qY ps[r + 1].1 (gs[r + 1]'(gL ▸ r1) - 1) := by
          conv_lhs => rw [show gs[r + 1]'(gL ▸ r1) = (gs[r + 1]'(gL ▸ r1) - 1) + 1 by omega]
          simp [qY, replicate_succ]
         have hp1 := h5 _ (bP r1)
         refine ⟨ps[r].2 ++ ps[r + 1].1, _, by simpa [V, sV, g2, append_assoc] using g0,
          by rw [cQ]; omega, Or.inl ?_⟩
         by_cases sU : ∀ a ∈ ps[r + 1].1, a ∈ yr
         · have heqF : yr.toFinset = ps[r + 1].1.toFinset := (Finset.eq_of_subset_of_card_le
            (fun a h => dE.mpr (sU a (dE.mp h)))
            (by simpa [sz, dif_pos h4, dif_pos r1] using mR (r + 1) (pL ▸ r1))).symm
           obtain ⟨b, hb, hn⟩ := sE r r1 fun a => by simpa [yr] using Finset.ext_iff.mp heqF a
           exact ⟨b, jG _ hb, hn⟩
         · obtain ⟨b, hb, hn⟩ : ∃ b ∈ ps[r + 1].1, b ∉ yr := by
            by_contra h; exact sU fun b m => dX fun n => h ⟨b, m, n⟩
           exact ⟨b, iV _ hb, hn⟩
       · exact ⟨V, [], (jJ V).symm, by
          simp [V, sV, drop_eq_nil_of_le (not_lt.mp r1)]; omega, Or.inr rfl⟩
      have hY1 : S ≤ Y.length := by
       simp only [Y, f, vS]; exact (fR S (bM _)).trans (fR _ yR.1)
      have hq : q = zB yr S (u ++ v) (U.length + Y.length) (c0' + Y.length) := by
       dsimp only [q]; rw [xU x0 ps gs r gL h4, append_assoc, h8,
        show qY ps[r].1 (gs[r]'(gL ▸ h4)) = Y by simp [gs, Y, yr],
        hrg Y V U.length c0' fun a m => by
         obtain ⟨_, h1, h2⟩ := mem_flatten.mp m; exact eq_of_mem_replicate h1 ▸ h2, hVu]
      obtain ⟨d, hd, fN⟩ := sT u v (U.length + Y.length) (c0' + Y.length) (by
        have h1 := fR S yR.1; have h2 :=
         Nat.le_mul_of_pos_left (S * yr.length) (bM (ts[r]'(ht ▸ hr))); simp only [Y, f, vS,
          fZ] at *; omega) huv
      rw [hq, fN]; dsimp only; refine ⟨by rw [h9]; omega, ?_⟩
      have lT : c0' + d < S * yr.length :=
       lt_of_lt_of_le (by dsimp [S]; omega) (Nat.le_mul_of_pos_right S yR.1)
      rw [show c0' + Y.length + d = (c0' + d) + (ts[r]'(ht ▸ hr) + 1) * (S * yr.length) by
       simp only [Y, f, vS, fZ, Nat.mul_left_comm, fP]; omega,
       add_mul_div_right _ _ (Nat.mul_pos (by dsimp [S]; omega) yR.1),
       div_eq_of_lt lT, Nat.zero_add]
     have e1 := eV t1 h0; have e2 := eV t2 h3; dsimp only at e1 e2; rw [eQ] at e1
     have tR : t1[r]'(h0 ▸ hr) = t2[r]'(h3 ▸ hr) := Nat.succ.inj (e1.2.symm.trans e2.2)
     have uL : (sV x0 (ps.take r) ((t1.map f).take r)).length = (sV x0 (ps.take r) ((t2.map f).take
       r)).length := by
      have h1 := e1.1; have h2 := e2.1; simp only [f, S] at h1 h2 ⊢; omega
     rw [xU x0 ps _ r (by simp [h0, pL]) h4,
      xU x0 ps _ r (by simp [h3, pL]) h4, append_assoc, append_assoc] at eQ
     obtain ⟨hU, yV⟩ := append_inj eQ uL; rw [getElem_map, getElem_map, tR] at yV
     have hV := (append_right_inj _).mp yV
     rw [← map_take, ← map_take] at hU; rw [← map_drop, ← map_drop] at hV
     have hL := ih r hr x0 (ps.take r) (by simp [pL]; omega) g3
      (fun p m => h5 p (fC m))
      (fun i hi => by simp only [length_take] at hi; simpa using sE i (by omega))
      _ _ (by simp [h0]; omega) (by simp [h3]; omega) hU
     have hR := ih (k - r) (by omega) ps[r].2 (ps.drop (r + 1)) (by simp [pL]) yR.2.2
      (fun p m => h5 p (fS m))
      (fun i hi => by
        simp only [length_drop] at hi; simpa [getElem_drop,
         Nat.add_assoc] using sE (r + 1 + i) (by omega))
      _ _ (by simp [h0]) (by simp [h3]) hV
     calc t1 = t1.take r ++ t1[r]'(h0 ▸ hr) :: t1.drop (r + 1) := by rw [← dP (h0 ▸ hr), fJ]
       _ = t2.take r ++ t2[r]'(h3 ▸ hr) :: t2.drop (r + 1) := by rw [hL, tR, hR]
       _ = t2 := by rw [← dP (h3 ▸ hr), fJ]
private theorem uH {n q : ℕ} {tr : TL} (tN : ∀ e ∈ tr, e.2.1 < n) :
    ∀ {P : Chain}, chainValid n q tr P →
      ∃ w ∈ chainLang tr P, ∀ a ∈ chainAlpha (atomAlpha n tr) P, a ∈ w
  | [], _ => ⟨[], rfl, fun _ h => (bK h).elim⟩
  | inl c :: _, hP =>
    let ⟨w, hw, ha⟩ := uH tN fun A m => hP A (aD _ m)
    ⟨c :: w, ⟨[c], rfl, w, hw, rfl⟩, fun a h =>
     (aP.mp h).elim (fun m => mem_singleton.mp m ▸ aC) (aD c ∘ ha a)⟩
  | inr (_, _, _) :: _, hP =>
    let ⟨hK, _, _, hp, hp'⟩ := hP _ aC
    let ⟨u, hu, hua⟩ := nW tN hK hp hp'
    let ⟨w, hw, ha⟩ := uH tN fun A m => hP A (aD _ m)
    ⟨u ++ w, ⟨u, hu, w, hw, rfl⟩, fun a h => aP.mpr ((aP.mp h).imp (hua a) (ha a))⟩
private theorem eB9 {n q : ℕ} {tr : TL} (tN : ∀ e ∈ tr, e.2.1 < n)
    {P : Chain} (hP : chainValid n q tr P) :
    ∀ (cur : ℕ) (J : List ℕ), cur ≤ P.length → J.Pairwise (· < ·) →
      (∀ i ∈ J, cur ≤ i ∧ ∃ hi : i < P.length, 0 < atomRank n q tr P[i]) →
      ∃ (x0 : List ℕ) (ps : List (List ℕ × List ℕ)), ps.length = J.length ∧
        (∀ a ∈ chainAlpha (atomAlpha n tr) ((P.drop cur).take (J.headD P.length - cur)), a ∈ x0) ∧
        (∀ i (hi : i < ps.length) (h0 : i < J.length) (h7 : J[i] < P.length), 1 ≤ ps[i].1.length ∧
          ∀ a, a ∈ ps[i].1 ↔ a ∈ atomAlpha n tr P[J[i]]) ∧
        (∀ i (hi : i + 1 < ps.length) (h0 : i + 1 < J.length),
          ∀ a ∈ intervalAlpha (atomAlpha n tr) P (J[i]'(Nat.lt_of_succ_lt h0)) J[i + 1],
            a ∈ ps[i].1 ∨ a ∈ ps[i].2 ∨ a ∈ ps[i + 1].1) ∧
        ∀ gs : List ℕ, gs.length = J.length → sV x0 ps gs ∈ chainLang tr (P.drop cur)
  | cur, [], _, _, _ =>
    let ⟨w, hw, ha⟩ := uH tN (P := P.drop cur) fun A m => hP A (fS m)
    ⟨w, [], rfl, fun a m => ha a (by simpa [take_of_length_le] using m), by simp, by simp,
     fun gs _ => by simpa [sV] using hw⟩
  | cur, j :: js, _, pW, hJ => by
    obtain ⟨hcj, jP, rK⟩ := hJ j aC; obtain ⟨h8, hjs⟩ := cS.mp pW
    obtain ⟨x1, ps, pL, hD, yA, iT, hM⟩ := eB9 tN hP (j + 1) js (by omega) hjs
     fun i hi => ⟨h8 i hi, (hJ i (aD _ hi)).2⟩
    obtain ⟨w0, hw0, ha0⟩ := uH tN (P := (P.drop cur).take (j - cur))
     fun A m => hP A (fS (fC m))
    cases e : P[j] with
    | inl _ => simp [e, atomRank] at rK
    | inr t =>
      rcases t with ⟨K, p, p'⟩
      obtain ⟨hK, _, hKr, hp, hp'⟩ := hP _ (e ▸ bP jP); obtain ⟨y0, h9, h3⟩ := nW tN hK hp hp
      obtain ⟨a0, h5⟩ := fX _ (nZ.mp hKr); obtain ⟨u, hur⟩ := hK.2 p hp p' hp'
      have hit : ∀ g, RunIn tr K p (qY y0 g) p := fun g => by
       induction g with | zero => exact .nil hp | succ _ ig => exact h9.append ig
      have h4 (a : ℕ) : a ∈ y0 ↔ a ∈ atomAlpha n tr P[j] := by
       simpa [e, atomAlpha] using ⟨h9.labels_mem_sccAlpha tN a, h3 a⟩
      refine ⟨w0, (y0, u ++ x1) :: ps, aH Nat.succ pL, ha0, fun i hi => ?_,
       fun i hi => ?_, fun gs hg => ?_⟩
      · intro h0 h7; cases i with
        | zero => exact ⟨length_pos_of_mem (h3 a0 h5), h4⟩
        | succ i => exact yA i (lt_of_succ_lt_succ hi) (lt_of_succ_lt_succ h0) h7
      · intro h0; cases i with
        | zero =>
          intro a ha; rcases js with _ | ⟨j2, js'⟩; · simp [pL] at hi
          obtain ⟨m, hmP, m1, m2, h6⟩ := eU.mp ha; have hj2 : j < j2 := h8 j2 aC
          simp only [getElem_cons_zero, getElem_cons_succ] at m1 m2
          rcases fD m1 with rfl | h1
          · exact Or.inl ((h4 a).mpr h6)
          · rcases fD m2 with rfl | h2
            · exact Or.inr (Or.inr (((yA 0 (by simp [pL]) (Nat.succ_pos _) hmP).2 a).mpr h6))
            · refine Or.inr (Or.inl (iV u (hD a (qL.mpr ?_))))
              exact ⟨m - (j + 1), by simp; omega, by simp [add_sub_of_le h1, h6]⟩
        | succ i => exact fun a ha => iT i (lt_of_succ_lt_succ hi) (lt_of_succ_lt_succ h0) a ha
      · rcases gs with _ | ⟨g, gs⟩; · cases hg
        have sP : P.drop cur = (P.drop cur).take (j - cur) ++ [inr (K, p, p')] ++ P.drop (j + 1) :=
          by
         conv_lhs => rw [← fJ (j - cur) (P.drop cur)]
         rw [drop_drop, show cur + (j - cur) = j by omega, dP jP, e, aJ]; rfl
        rw [sP, aJ, kN]; simp only [sV, zipWith_cons_cons, flatten_cons]
        exact ⟨w0, hw0, _, ⟨qY y0 g ++ u, (hit g).append hur, sV x1 ps gs, hM gs (Nat.succ.inj hg),
         rfl⟩, by simp [sV, append_assoc]⟩

/-- Theorem 7c.1 (Comment 1): `langCountLe L N ≤ C * N ^ d` forces `o(L) < ω ^ (d + 1)`. -/
theorem comment1_polynomial_growth_bound {n : ℕ} {σ : Type} [Finite σ]
    (D : DFA (Fin n) σ) (d C N0 : ℕ)
    (hpoly : ∀ N ≥ N0, langCountLe (D.accepts : Set (List (Fin n))) N ≤ C * N ^ d) :
    subwordOrdinal (D.accepts : Set (List (Fin n))) < ω ^ ((d + 1 : ℕ) : Ordinal) := by
 classical
 cases nonempty_fintype σ
 let q := dN σ; let eσ := equivFin σ
 let E := rG n q (Equiv.refl (Fin n)) eσ D
 let M := dfaToNFA E; let cd := condenseNFA M
 obtain ⟨tN, ⟨_, _, _, _, _, _, cV⟩, hlang⟩ := yF M; have fN {w : List ℕ} (hw : w ∈ nfaLang M) :
  ∃ v : List (Fin n), v ∈ D.accepts ∧ v.map Fin.val = w :=
  (tB (Equiv.refl (Fin n)) eσ D w).mp ((nD2 E) ▸ hw)
 have cN {ι : Type} [Fintype ι] (B : ℕ) (hB : N0 ≤ B) (raw : ι → List ℕ) (iJ : Injective raw)
  (hm : ∀ x, raw x ∈ nfaLang M) (hl : ∀ x, (raw x).length ≤ B) : dN ι ≤ C * B ^ d :=
  (eC3 (L := (D.accepts : Set (List (Fin n)))) (N := B) (fun x => (fN (hm x)).choose)
   (fun x y e =>
     iJ ((fN (hm x)).choose_spec.2.symm.trans ((aH _ e).trans (fN (hm y)).choose_spec.2)))
   fun x => let ⟨h1, h2⟩ := (fN (hm x)).choose_spec;
            ⟨by rw [← length_map Fin.val, h2]; exact hl x, h1⟩).trans
   (hpoly B hB)
 have h9 (P : Chain) (h6 : P ∈ cd.2) :
  evalExpPoly (chainCliqueExp n q cd.1 P) < ((d + 1 : ℕ) : Ordinal) := by
  have h5 : chainValid n q cd.1 P := (cV P h6).1
  have pB : chainLang cd.1 P ⊆ nfaLang M := fun _ h => hlang ▸ dY h6 h
  have g0 (i : ℕ) (hi : i < P.length) : atomRank n q cd.1 P[i] ≤ 1 := by
   by_contra gT
   obtain ⟨wL, hwL, _⟩ := uH tN (P := P.take i) fun A m => h5 A (fC m)
   obtain ⟨wR, hwR, _⟩ := uH tN (P := P.drop (i + 1)) fun A m => h5 A (fS m)
   cases e : P[i] with
   | inl _ => simp [e, atomRank] at gT
   | inr t =>
     rcases t with ⟨K, p, p'⟩
     obtain ⟨hK, g5, _, hp, hp'⟩ := h5 _ (e ▸ bP hi)
     have r2 : 2 ≤ sccRank n q cd.1 K := by simp [e, atomRank] at gT; omega
     obtain ⟨a, ha, u, hu, hfu⟩ := xA (show sccRank n q cd.1 K = (sccRank n q cd.1 K - 1) + 1 by
       omega) (by omega)
     let K' := sccIn q (oV cd.1 a) K u
     have hK' := (wB (trans := oV cd.1 a) hK.1 g5 u).1
     have hu' : u ∈ K' := (eK hK.1 g5).mpr ⟨hu, ⟨[], .nil hu⟩, ⟨[], .nil hu⟩⟩
     obtain ⟨c, hc⟩ :=
       exists_mem_of_ne_nil _ (nZ.mp (show 1 ≤ sccRank n q (oV cd.1 a) K' by
         dsimp only [K']; omega))
     obtain ⟨_, x1, g6, x2, hx2, hce⟩ := gP.mp hc
     obtain ⟨p1, hp1⟩ := hK'.2 u hu' x1 g6; obtain ⟨p2, hp2⟩ := hK'.2 x2 hx2 u hu'
     have g7 := hp1.append (.cons g6 hce hp2); have nA : a ∉ p1 ++ c :: p2 := by
      have : ∀ {s t w}, RunIn (oV cd.1 a) K' s w t → a ∉ w := by
       intro _ _ _ h; induction h with
       | nil => exact bK
       | @cons _ b _ _ _ _ he _ ih =>
         intro m; rcases aE.mp m with rfl | m
         · have := (mem_filter.mp he).2; simp [beq_refl] at this
         · exact ih m
      exact this g7
     obtain ⟨_, z1, g8, z2, hz2, hae⟩ := gP.mp ha
     obtain ⟨q1, hq1⟩ := hK.2 u hu z1 g8; obtain ⟨q2, hq2⟩ := hK.2 z2 hz2 u hu
     let y1 := p1 ++ c :: p2; let y2 := q1 ++ a :: q2
     have r1 : RunIn cd.1 K u y1 u := g7.mono (fun _ h => (aA.mp h).1) fun _ => mZ
     have hr2' : RunIn cd.1 K u y2 u := hq1.append (.cons g8 hae hq2)
     let b1 := qY y1 y2.length; let b2 := qY y2 y1.length; let L := y1.length * y2.length
     have g9 : b1.length = L := by rw [vS, fP]
     have k0 : b2.length = L := vS y2 y1.length
     have hL : 1 ≤ L := Nat.mul_pos (by simp [y1]) (by simp [y2])
     have g1 : b1 ≠ b2 := fun eb => nA (by
      have : a ∈ b2 := mem_flatten.mpr ⟨y2, mem_replicate.mpr ⟨by simp [y1], rfl⟩, by simp [y2]⟩
      obtain ⟨_, m1, m2⟩ := mem_flatten.mp (eb ▸ this); rw [eq_of_mem_replicate m1] at m2; exact m2)
     have hit {z} (hz : RunIn cd.1 K u z u) : ∀ m, RunIn cd.1 K u (qY z m) u := fun m => by
      induction m with | zero => exact .nil hu | succ _ ih => exact hz.append ih
     obtain ⟨gL, hgL⟩ := hK.2 p hp u hu; obtain ⟨gR, hgR⟩ := hK.2 u hu p' hp'
     let enc (bs : List Bool) : List ℕ := (bs.map fun b => if b then b1 else b2).flatten
     have h7 : ∀ bs, (enc bs).length = bs.length * L ∧ RunIn cd.1 K u (enc bs) u := fun bs => by
      induction bs with
      | nil => exact ⟨by simp [enc], .nil hu⟩
      | cons b bs ib =>
        cases b <;> exact ⟨by simp [enc, g9, k0, ib.1, Nat.succ_mul, Nat.add_comm],
         (hit (by assumption) _).append ib.2⟩
     have iJ : ∀ {u1 u2 : List Bool}, u1.length = u2.length → enc u1 = enc u2 → u1 = u2 := by
      intro u1; induction u1 with
      | nil => intro u2 hl _; exact (dD hl.symm).symm
      | cons b1' s1 ih =>
        intro u2 hl he; rcases u2 with _ | ⟨b2', s2⟩; · cases hl
        obtain ⟨h0, ht⟩ := append_inj he (by cases b1' <;> cases b2' <;> simp [g9, k0])
        exact congr_arg₂ cons (by cases b1' <;> cases b2' <;> simp_all [g1.symm]) (ih (Nat.succ.inj
          hl) ht)
     let B := wL.length + gL.length + gR.length + wR.length + N0 + 1 + L
     let A := (C + 1) * (B * (d + 1)) ^ d + 1; let s := 2 * A; let k := (d + 1) * s
     have h8 : 1 ≤ s := by dsimp [s, A]; omega
     have k1 : 1 ≤ k := jY (bM d) h8; have k2 : A * s < 2 ^ s := by
      have h1 : A < 2 ^ A := Nat.lt_two_pow_self; have h2 : 2 * A ≤ 2 ^ A := by
       have g2 (x : ℕ) : 1 ≤ x → 2 * x ≤ 2 ^ x := by
         induction x with
         | zero => omega
         | succ m im =>
           intro _; cases m with | zero => omega | succ k => rw [fQ]; have := im (bM k); omega
       exact g2 A (by dsimp [A]; omega)
      calc A * (2 * A) < 2 ^ A * (2 * A) := Nat.mul_lt_mul_of_pos_right h1 h8
        _ ≤ 2 ^ A * 2 ^ A := lW _ h2
        _ = 2 ^ (2 * A) := by rw [← Nat.pow_add, Nat.two_mul]
     have lT : C * (B * k) ^ d < 2 ^ k := by
      have hA1 : (C + 1) * (B * (d + 1)) ^ d < 2 ^ s := (fH (fK _) (fR A h8)).trans k2
      have hs2 : s ^ d ≤ (2 ^ s) ^ d :=
       Nat.pow_le_pow_left ((Nat.le_mul_of_pos_left s (by dsimp [A]; omega)).trans k2.le) d
      calc
        C * (B * k) ^ d ≤ (C + 1) * (B * (d + 1)) ^ d * s ^ d := by
          rw [show B * k = B * (d + 1) * s by simp [k, Nat.mul_assoc],
            Nat.mul_pow, ← Nat.mul_assoc]; exact iH _ (iH _ (le_succ C))
        _ < 2 ^ s * (2 ^ s) ^ d := fH (Nat.mul_lt_mul_of_pos_right hA1 (Nat.pow_pos h8)) (lW _ hs2)
        _ = 2 ^ k := by
          rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; simp [k, Nat.succ_mul, Nat.mul_comm,
           Nat.add_comm]
     have cD := cN (B * k) ((by dsimp [B]; omega : N0 ≤ B).trans (Nat.le_mul_of_pos_right B k1))
      (fun f : Fin k → Bool => wL ++ (gL ++ enc (ofFn f) ++ gR) ++ wR)
      (fun f1 f2 he => ofFn_injective (iJ (by simp) (by simpa [append_assoc] using he)))
      (fun f => pB (by
       have hPe : P = P.take i ++ inr (K, p, p') :: P.drop (i + 1) := by
         conv_lhs => rw [← fJ i P, dP hi, e]
       rw [hPe]
       rw [kN]; exact ⟨wL, hwL, _, ⟨_, (hgL.append (h7 (ofFn f)).2).append hgR, wR, hwR, rfl⟩, by
         simp [append_assoc]⟩))
      fun f => by
       simp only [cQ, (h7 _).1, length_ofFn]
       have : B * k = (wL.length + gL.length + gR.length + wR.length + N0 + 1) * k + L * k := jX ..
       have := fR (wL.length + gL.length + gR.length + wR.length + N0 + 1) k1; rw [fP k L]; omega
     simp only [card_fun, card_bool, Fintype.card_fin] at cD; omega
  have g3 (J : List ℕ) (hJm : J ∈ (range P.length).sublists.filter
   (isIndepClique (atomAlpha n cd.1) (atomRank n q cd.1) P)) :
   evalExpPoly (oU (atomRank n q cd.1) P J) ≤ (d : Ordinal) := by
   obtain ⟨k3, jC⟩ := aA.mp hJm; have pW : J.Pairwise (· < ·) := lY.sublist (mem_sublists.mp k3)
   have jR (i : ℕ) (hi : i ∈ J) : ∃ iP : i < P.length, atomRank n q cd.1 P[i] = 1 := by
    have iP := aM.mp ((mem_sublists.mp k3).subset hi); have h1 := all_eq_true.mp jC i hi
    simp only [aK iP, aY, aW] at h1; have := g0 i iP; exact ⟨iP, by omega⟩
   have eV : ∀ L : List ℕ, (∀ i ∈ L, ∃ h : i < P.length, atomRank n q cd.1 P[i] = 1) →
    evalExpPoly (oU (atomRank n q cd.1) P L) = (L.length : Ordinal) := fun L => by
    induction L with
    | nil => exact fun _ => by simp [indexSetExp, evalExpPoly]
    | cons j js ij =>
      intro hL; obtain ⟨jP, hj1⟩ := hL j aC; rw [gC, ij fun i m => hL i (aD _ m),
       show evalExpPoly (oU (atomRank n q cd.1) P [j]) = (1 : Ordinal) by
        simp [indexSetExp, getElem?_eq_getElem jP, hj1, expPolyInsert, evalExpPoly],
       show (1 : Ordinal) = ((1 : ℕ) : Ordinal) from Nat.cast_one.symm, zH 1 js.length, bV,
         cT 1 js.length]
   rw [eV J jR, lA]; by_contra gT
   let K := J.take (d + 1); have k4 : K.length = d + 1 := length_take_of_le (by omega)
   have kP : K.Pairwise (· < ·) := pW.take
   obtain ⟨x0, ps, pL, _, yA, iT, hM⟩ := eB9 tN h5 0 K (bX _) kP
    fun i hi => let ⟨h1, h2⟩ := jR i (fC hi); ⟨bX _, h1, h2 ▸ Nat.zero_lt_one⟩
   rw [k4] at pL; rw [drop_zero, k4] at hM
   let M0 := (x0.length :: ps.flatMap fun p => [p.1.length, p.2.length]).foldl max 1
   have mX := mV id (x0.length :: ps.flatMap fun p => [p.1.length, p.2.length]) 1
   have iJ := eF7 mX.1 (d + 1) x0 ps pL (mX.2.1 _ aC)
    (fun p hp => by
     obtain ⟨i, hi, ep⟩ := getElem_of_mem hp; have k5 : i < K.length := by omega
     exact ⟨ep ▸ (yA i hi k5 (jR K[i] (mem_of_mem_take (getElem_mem k5))).1).1,
       mX.2.1 _ (mem_cons_of_mem _ (mem_flatMap.mpr ⟨_, hp, by simp⟩)),
      mX.2.1 _ (mem_cons_of_mem _ (mem_flatMap.mpr ⟨_, hp, by simp⟩))⟩)
    fun r hr qA => by
     have r1 : r + 1 < K.length := by omega
     have k6 : K[r] < K[r + 1] := pairwise_iff_getElem.mp kP r (r + 1) (by omega) r1 (fK r)
     have k7 := fC (bP (show r < K.length by omega))
     have k8 := fC (bP r1); obtain ⟨iP, hri⟩ := jR K[r] k7; obtain ⟨jP, hrj⟩ := jR K[r + 1] k8
     have k9 := all_eq_true.mp jC K[r] k7; rw [aK iP, aY] at k9
     have cJ := (or_iff_right (bG.mpr (k6.ne ∘ bF.mp) ▸ Bool.false_ne_true)).mp
      (Bool.or_eq_true _ _ |>.mp (all_eq_true.mp k9.2 K[r + 1] k8))
     have nA := ((rN k6 jP).mp cJ).2.2 (hri.trans hrj.symm)
     have ha1 := (yA r (by omega) (by omega) iP).2; have ha2 := (yA (r + 1) hr (by omega) jP).2
     have : ∃ b ∈ intervalAlpha (atomAlpha n cd.1) P K[r] K[r + 1], b ∉ ps[r].1 := by
      by_contra h
      have h1 (b : ℕ) (hb : b ∈ intervalAlpha (atomAlpha n cd.1) P K[r] K[r + 1]) : b ∈ ps[r].1 :=
       dX fun hn => h ⟨b, hb, hn⟩
      exact nA ⟨fun b hb => (ha1 b).mp (h1 b hb), fun b hb => (ha2 b).mp ((qA b).mp (h1 b hb))⟩
     obtain ⟨b, hb, g4⟩ := this
     exact ⟨b, ((iT r hr (by omega) b hb).resolve_left g4).resolve_right (g4 ∘ (qA b).mpr), g4⟩
   let S := 5 * M0; let B := (d + 2) * M0 + (d + 1) * (M0 * S)
   let T := max (N0 + 1) ((C + 1) * B ^ d + 1); have hT : 1 ≤ T := by dsimp [T]; omega
   have hB : 1 ≤ B := by
     have := mX.1; dsimp [B]; exact Nat.le_add_right_of_le (Nat.mul_pos (by omega) this)
   have zL : ∀ (qs : List (List ℕ × List ℕ)) (gs : List ℕ),
    (∀ p ∈ qs, p.1.length ≤ M0 ∧ p.2.length ≤ M0) → (∀ g ∈ gs, g ≤ S * T) →
    (zipWith (fun p g => qY p.1 g ++ p.2) qs gs).flatten.length ≤ qs.length * (M0 * S * T + M0) :=
      by
    intro qs; induction qs with
    | nil => simp
    | cons p qs iq =>
      intro gs hq hg; rcases gs with _ | ⟨g, gs⟩; · simp
      obtain ⟨h1, h2⟩ := hq p aC; have h3 : g * p.1.length ≤ M0 * S * T := by
       have := Nat.mul_le_mul (hg g mem_cons_self) h1; simpa [Nat.mul_comm, Nat.mul_left_comm,
         Nat.mul_assoc] using this
      have h4 := iq gs (fun r m => hq r (aD _ m)) (fun x m => hg x (aD _ m))
      simp only [zipWith_cons_cons, flatten_cons, cQ, vS, bV, dT]; omega
   have cD := cN (B * T) ((by dsimp [T]; omega : N0 ≤ T).trans (Nat.le_mul_of_pos_left T hB))
    (fun f : Fin (d + 1) → Fin T => sV x0 ps ((ofFn fun i => (f i).1).map fun t => S * (t + 1)))
    (fun f1 f2 he => funext fun i => Fin.ext (by
     have := congrFun (ofFn_injective (iJ _ _ (by simp) (by simp) he)) i; simpa using this))
    (fun _ => pB (hM _ (by simp)))
    fun f => by
     simp only [sV, cQ]
     have h0 := zL ps ((ofFn fun i => (f i).1).map fun t => S * (t + 1)) (fun p hp =>
      ⟨mX.2.1 _ (mem_cons_of_mem _ (mem_flatMap.mpr ⟨_, hp, by simp⟩)),
       mX.2.1 _ (mem_cons_of_mem _ (mem_flatMap.mpr ⟨_, hp, by simp⟩))⟩)
      fun g hg => by
        obtain ⟨_, m, rfl⟩ := aF.mp hg; obtain ⟨i, rfl⟩ :=
         mem_ofFn.mp m; exact lW S (Nat.succ_le_of_lt (f i).2)
     have hx0 : x0.length ≤ M0 := mX.2.1 _ aC
     have bD : M0 + (d + 1) * (M0 * S * T + M0) ≤ B * T := calc
      M0 + (d + 1) * (M0 * S * T + M0) = (d + 2) * M0 + (d + 1) * (M0 * S) * T := by
       rw [Nat.mul_add, cT ((d + 1) * _), ← jW,
        show M0 + (d + 1) * M0 = (d + 2) * M0 by
          simp [Nat.succ_mul, Nat.add_comm], ← Nat.mul_assoc, ← Nat.mul_assoc]
      _ ≤ (d + 2) * M0 * T + (d + 1) * (M0 * S) * T := Nat.add_le_add_right (fR _ hT) _
      _ = B * T := (jX ..).symm
     exact (Nat.add_le_add hx0 (by simpa only [pL] using h0)).trans bD
   simp only [card_fun, Fintype.card_fin] at cD; have hup : C * (B * T) ^ d < T ^ (d + 1) := by
    rw [Nat.mul_pow, ← fZ, Nat.pow_succ']
    exact Nat.mul_lt_mul_of_pos_right
     ((iH _ (le_succ C)).trans_lt ((fK _).trans_le (dH ..)))
     (Nat.pow_pos hT)
   omega
  have hf : ∀ (ls : List (List ℕ)) (b : EP),
   (∀ J ∈ ls, evalExpPoly (oU (atomRank n q cd.1) P J) ≤ (d : Ordinal)) →
   evalExpPoly b ≤ (d : Ordinal) →
   evalExpPoly (ls.foldl (fun a J => if expPolyLt a (oU (atomRank n q cd.1) P J)
    then oU (atomRank n q cd.1) P J else a) b) ≤ (d : Ordinal) := fun ls => by
   induction ls with
   | nil => exact fun _ _ h => h
   | cons J ls il =>
     intro b hl hb; simp only [bU]; split_ifs
     · exact il _ (fun X m => hl X (aD _ m)) (hl J aC)
     · exact il b (fun X m => hl X (aD _ m)) hb
  exact (hf _ [] g3 bot_le).trans_lt (iB.mpr (fK d))
 rw [subwordOrdinal_mathlib_DFA (Equiv.refl (Fin n)) eσ D, ← (sDF E).2, ← nD2, hlang]
 have hun : ∀ ps : List Chain, (∀ P ∈ ps, P ∈ cd.2) →
  subwordOrdinal (⋃ P ∈ ps, chainLang cd.1 P) < ω ^ ((d + 1 : ℕ) : Ordinal) := fun ps => by
  induction ps with
  | nil => exact fun _ => by simp [gF]
  | cons P ps ip =>
    intro hp; have h6 := hp P aC; have h5 := (cV P h6).1; have sC := sCL n q tN h5
    simp only [aE, iUnion_iUnion_eq_or_left]
    exact (kA (gM tN h5)
     (sX ps (chainLang cd.1) fun Q m => gM tN (cV Q (hp Q (aD _ m))).1)).trans_lt
     (eD (by rw [sC.2.2, ← sC.2.1]; exact (cG aX).mpr (h9 P h6)) (ip fun Q m => hp Q (aD _ m)))
 exact hun cd.2 fun _ h => h

private abbrev cPB := @comment1_polynomial_growth_bound
private def yS (n : ℕ) (hn : 2 ≤ n) : ℕ → RE (Fin n)
  | 0 => 1
  | 1 => (char ⟨0, by omega⟩).star
  | k + 2 => (char ⟨0, by omega⟩).star *
     (char ⟨1, by omega⟩ * yS n hn (k + 1))

theorem comment1_polynomial_growth_sharp (n d : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d) :
    ∃ (σ : Type) (_ : Fintype σ) (D : DFA (Fin n) σ),
      (∀ N : ℕ, langCountLe (D.accepts : Set (List (Fin n))) N ≤ (N + 1) ^ d) ∧
      subwordOrdinal (D.accepts : Set (List (Fin n))) = ω ^ (d : Ordinal) := by
 let a0 : Fin n := ⟨0, by omega⟩; let a1 : Fin n := ⟨1, by omega⟩
 have zM (w : List (Fin n)) : w ∈ ((.char a0 : RE _).star).matches' ↔ ∀ c ∈ w, c = a0 := by
  simpa [tF, uC] using xF [a0] w
 have zO : subwordOrdinal (((.char a0 : RE _).star).matches' : Set _) = ω := by
  rw [show (((.char a0 : RegularExpression _).star).matches' : Set _) = { w | ∀ c ∈ w, c ∈ [a0] } by
   ext w; simp only [bC, zM]; rfl]
  simpa using tY (nodup_singleton a0) (cons_ne_nil a0 [])
 let en (N : ℕ) (m : ℕ) : List (List (Fin n)) := Nat.rec ((range (N + 1)).map (aR · a0)) (fun _ r =>
   (range (N + 1)).flatMap fun i => r.map (aR i a0 ++ a1 :: ·)) m
 have sP (m : ℕ) : subwordOrdinal ((yS n hn (m + 1)).matches' : Set _) = ω ^ ((m + 1 : ℕ) : Ordinal)
   ∧
  ∀ N, (en N m).length = (N + 1) ^ (m + 1) ∧ ∀ w ∈ (yS n hn (m + 1)).matches',
    w.length ≤ N → w ∈ en N m := by
  induction m with
  | zero => exact ⟨by simpa [yS] using zO, fun N => ⟨by simp [en], fun w hw hN => List.mem_map.mpr
     ⟨w.length, aM.mpr (fY hN), (lH.mpr ⟨rfl, (zM w).mp hw⟩).symm⟩⟩⟩
  | succ m iM =>
    obtain ⟨ho, he⟩ := iM; have hm (w : List (Fin n)) := eC8 (char a0).star (yS n hn (m + 1)) a1 w
    refine ⟨aS (by
     rw [show ((yS n hn (m + 2)).matches' : Set _) = _ from cZ hm]
     refine (xW a1 (by rw [zO, opow_one]) ho.le).trans_eq ?_
     rw [show (1 : Ordinal) = ((1 : ℕ) : Ordinal) from Nat.cast_one.symm,
       zH]; congr 1; norm_cast; omega)
     (by have hg := vV a1 (L := ((yS n hn (m + 2)).matches' : Set _))
          (A := ((char a0).star.matches' : Set _)) (B := ((yS n hn (m + 1)).matches' : Set _))
          (fun u hu h => by have := (zM u).mp hu a1 h; simp [a0, a1] at this)
          fun u hu v hv => (hm _).mpr ⟨u, hu, v, hv, rfl⟩
         rwa [zO, ho, ← opow_one_add,
           show (1 : Ordinal) + ((m + 1 : ℕ) : Ordinal) = ((m + 1 + 1 : ℕ) : Ordinal) by
             norm_cast; omega] at hg),
     fun N => ⟨?_, fun w hw hN => ?_⟩⟩
    · change ((range (N + 1)).flatMap fun i =>
       (en N m).map _).length = _; simp [length_flatMap, (he N).1, Nat.pow_succ, Nat.mul_comm]
    · obtain ⟨u, hu, v, hv, rfl⟩ := (hm w).mp hw; simp only [cQ, bV] at hN
      exact aQ.mpr ⟨u.length, aM.mpr (by omega), aF.mpr
       ⟨v, (he N).2 v hv (by omega), by dsimp only [aR]; rw [← lH.mpr ⟨rfl, (zM u).mp hu⟩]⟩⟩
 obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
 obtain ⟨σ, hσ, D, hD⟩ := qX (yS n hn (k + 1))
 refine ⟨σ, hσ, D, fun N => ?_, hD ▸ (sP k).1⟩; classical
 let all := (range (N + 1)).flatMap fun j => (finWords n j).filter fun w =>
   @ite Bool (w ∈ (D.accepts : Set _)) (Classical.propDecidable _) true false
 have hl : langCountLe (D.accepts : Set _) N = all.length := by
  dsimp [all, langCountLe]; generalize range (N + 1) = js
  induction js with | nil => rfl | cons _ _ ij => simp only [flatMap_cons, cQ, foldr_cons, ij]; rfl
 have nD : all.Nodup := nN (fun j _ => (kQ n j).1.filter _)
  (dQ.imp fun h w a b => h (((kQ n _).2.2 w).mp (aA.mp a).1 |>.symm.trans
   (((kQ n _).2.2 w).mp (aA.mp b).1)))
 rw [hl, ← fT nD, ← ((sP k).2 N).1]; exact (fcl fun w hw => by
  obtain ⟨j, hj, hf⟩ := aQ.mp (dE.mp hw); obtain ⟨hj', ha⟩ := aA.mp hf
  exact dE.mpr (((sP k).2 N).2 w (by rw [← hD]; split_ifs at ha with h; exact h)
   (by have := ((kQ n j).2.2 w).mp hj'; have := aM.mp hj; omega))).trans (toFinset_card_le _)

theorem comment1_downward_closed_regular {n : ℕ} (L : Set (List (Fin n)))
    (hdc : ∀ ⦃u v : List (Fin n)⦄, v ∈ L → u <+ v → u ∈ L) :
    ∃ ws : List (List ℕ), { u : List ℕ | ∃ v ∈ L,
                                         v.map Fin.val = u } = dfaLanguage (avoidingDFA n ws) ∧
      subwordOrdinal L = evalOrdCNF (computeDFAOrdinal (avoidingDFA n ws)) := by
 let M : Set (List (Fin n)) := { w | w ∉ L ∧ ∀ u, u <+ w → u ≠ w → u ∈ L }
 have hf : M.Finite := not_infinite.mp fun hi => by
  have := hi.to_subtype; let f := Infinite.natEmbedding M;
                         obtain ⟨i, j, l, s⟩ := higman_sublist (fun k => (f k).1)
  exact (f i).2.1 ((f j).2.2 _ s fun e => l.ne (f.injective (bQ e)))
 have aV v : v ∈ L ↔ ∀ w ∈ M, ¬ w <+ v := ⟨fun hv _ h s => h.1 (hdc hv s), fun ha => by
  induction hl : v.length using Nat.strongRecOn generalizing v with
  | ind _ ih => exact by_contra fun hn => ha v ⟨hn, fun u s ne => ih u.length
     (hl ▸ jF s.length_le (ne ∘ s.eq_of_length)) u (fun w m t =>
       ha w m (Sublist.trans t s)) rfl⟩ (.refl v)⟩
 have eQ : { u | ∃ v ∈ L,
                 v.map Fin.val = u } = dfaLanguage (avoidingDFA n (hf.toFinset.toList.map (map
                  Fin.val))) := by
  rw [dAV]; ext u; refine ⟨?_, fun ⟨hb, ha⟩ => ?_⟩
  · rintro ⟨v, hv, rfl⟩; refine ⟨by simp, fun _ hw s => ?_⟩
    obtain ⟨w, wm, rfl⟩ := aF.mp hw; obtain ⟨z, hz, e⟩ := iZ.mp s
    exact (aV v).mp hv w (hf.mem_toFinset.mp (Finset.mem_toList.mp wm)) (dU.mpr iG e ▸ hz)
  · obtain ⟨v, hv⟩ := gX n u hb; subst hv
    exact ⟨v, (aV v).mpr fun w m s =>
      ha _ (cU (Finset.mem_toList.mpr (hf.mem_toFinset.mpr m))) (s.map Fin.val), rfl⟩
 refine ⟨_, eQ, ?_⟩
 rw [← (subwordOrdinal_dfaLanguage_eq _).2, ← eQ, subwordOrdinal_eq_toFinLang (n := n) (by
   rintro _ ⟨_, _, rfl⟩; simp),
  show toFinLang n { u | ∃ v ∈ L, v.map Fin.val = u } = L from cZ fun v =>
   ⟨fun ⟨v', h, e⟩ => dU.mpr iG e ▸ h, (⟨v, ·, rfl⟩)⟩]
private def eB0 {n : ℕ} (a b : Fin n) : ℕ → List (List (Fin n))
  | 0 => [[]]
  | k + 1 => (eB0 a b k).map (a :: ·) ++ (eB0 a b k).map (b :: ·)
private theorem tK {n : ℕ} {a b : Fin n} (hab : a ≠ b) (k : ℕ) :
    (eB0 a b k).Nodup ∧ (eB0 a b k).length = 2 ^ k ∧
      ∀ w, w ∈ eB0 a b k ↔ w.length = k ∧ ∀ c ∈ w, c = a ∨ c = b := by
 induction k with
 | zero => exact ⟨nodup_singleton [], rfl, fun w => by cases w <;> simp [eB0]⟩
 | succ k ih =>
   refine ⟨(ih.1.map cons_injective).append (ih.1.map cons_injective) fun _ h1 h2 => by
    obtain ⟨_, _, rfl⟩ := aF.mp h1; obtain ⟨_, _, e⟩ := aF.mp h2
    exact hab (List.cons.inj e).1.symm,
    by simp [eB0, ih.2.1, Nat.pow_succ, Nat.mul_two], fun w => ?_⟩
   cases w with
   | nil => simp [eB0]
   | cons c ws =>
     simp only [eB0, aP, aF, List.cons.injEq, exists_eq_right_right, ih.2.2, bV, Nat.succ.injEq]
     exact ⟨fun h => h.elim (fun ⟨⟨l, r⟩, e⟩ => ⟨l, fun x m =>
      (aE.mp m).elim (fun h => Or.inl (h.trans e.symm)) (r x)⟩)
      fun ⟨⟨l, r⟩, e⟩ => ⟨l, fun x m => (aE.mp m).elim (fun h => Or.inr (h.trans e.symm)) (r x)⟩,
      fun ⟨l, r⟩ => (r c aC).elim
       (fun e => Or.inl ⟨⟨l, fun x m => r x (aD _ m)⟩, e.symm⟩)
       fun e => Or.inr ⟨⟨l, fun x m => r x (aD _ m)⟩, e.symm⟩⟩
private theorem eC6 {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    subwordOrdinal { w : List (Fin n) | ∀ c ∈ w, c = a ∨ c = b } = ω ^ ω := by
 have h := tY (S := [a, b]) (by simp [hab]) (cons_ne_nil _ _); simpa using h
private theorem eD7 {n : ℕ} (a : Fin n) :
    subwordOrdinal { w : List (Fin n) | ∀ c ∈ w, c = a } = ω := by
 have h := tY (S := [a]) (dV a) (jH _ _); simpa using h
private theorem eB6 : ∀ N : ℕ, ((List.range (N + 1)).map fun k => 2 ^ k).sum = 2 ^ (N + 1) - 1
  | 0 => rfl
  | N + 1 => by
    rw [List.range_succ, map_append, sum_append_nat, eB6 N, map_singleton,
     sum_singleton, fQ, Nat.mul_two]
    have : 1 ≤ 2 ^ (N + 1) := Nat.one_le_two_pow; omega
private theorem zQ {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (N : ℕ) :
    let xs := eB0 a b N ++ (eB0 a c N).filter (· != aR N a)
    xs.Nodup ∧ xs.length = 2 ^ (N + 1) - 1 ∧
      ∀ w, w ∈ xs ↔ w.length = N ∧ ((∀ x ∈ w, x = a ∨ x = b) ∨ ∀ x ∈ w, x = a ∨ x = c) := by
 have h1 := tK hab N; have h2 := tK hac N
 have hr : ∀ {w : List (Fin n)}, w.length = N → (w = aR N a ↔ ∀ x ∈ w, x = a) :=
  fun hl => by rw [← hl, lH, and_iff_right rfl]
 refine ⟨h1.1.append (h2.1.filter _) fun w m1 m2 => by
  obtain ⟨m2, nE⟩ := aA.mp m2
  obtain ⟨hl, r1⟩ := (h1.2.2 w).mp m1; obtain ⟨_, r2⟩ := (h2.2.2 w).mp m2
  exact bne_iff_ne.mp nE ((hr hl).mpr fun x hx =>
   (r1 x hx).resolve_right fun eb => (r2 x hx).elim (fun ea =>
     hab (ea.symm.trans eb)) (hbc ∘ eb.symm.trans)),
  by
    rw [cQ, xV h2.1 ((h2.2.2 _).mpr ⟨length_replicate ..,
      fun _ m => Or.inl (eq_of_mem_replicate m)⟩), h1.2.1, h2.2.1, fQ, Nat.mul_two]
    have := @Nat.one_le_two_pow N; omega,
  fun w => by
   simp only [aP, aA, h1.2.2, h2.2.2, bne_iff_ne]
   exact ⟨fun h => h.elim (fun ⟨l, r⟩ => ⟨l, Or.inl r⟩) fun ⟨⟨l, r⟩, _⟩ => ⟨l, Or.inr r⟩,
    fun ⟨l, h⟩ => h.elim (fun r => Or.inl ⟨l, r⟩) fun r =>
     if e : w = aR N a then Or.inl ⟨l, fun x m => Or.inl ((hr l).mp e x m)⟩
     else Or.inr ⟨⟨l, r⟩, e⟩⟩⟩
private theorem zG {n : ℕ} (c : Fin n) {A B L : Set (List (Fin n))}
    (hA : A ⊆ L) (hB : B ⊆ L) (hnA : ∀ u ∈ A, c ∉ u)
    (hBp : ∀ u ∈ B, u ++ [c] ∈ B) :
    subwordOrdinal A + subwordOrdinal B ≤ subwordOrdinal L := by
 have eQ : subwordOrdinal { u ∈ B | 1 ≤ u.count c } = subwordOrdinal B :=
  aS (oE fun _ h => h.1)
   ((tP B [c]).symm.trans_le (oE fun _ ⟨u, hu, e⟩ =>
    e ▸ ⟨hBp u hu, by simp⟩))
 have h := uV c 1 (A := A) (B := { u ∈ B | 1 ≤ u.count c }) hA (fun _ h => hB h.1)
  (fun u hu => by simp [count_eq_zero.mpr (hnA u hu)]) fun _ h => h.2
 rwa [eQ] at h
private theorem xQ (k : ℕ) :
    ordNAdd (ω ^ ω) (ω ^ ω * (k : Ordinal)) = ω ^ ω * ((k + 1 : ℕ) : Ordinal) ∧
    (ω : Ordinal.{0}) ^ ω + ω ^ ω * (k : Ordinal) = ω ^ ω * ((k + 1 : ℕ) : Ordinal) :=
  ⟨eY ω k,
   by cases k with
      | zero => simp
      | succ m => rw [show ((m + 1 + 1 : ℕ) : Ordinal) = 1 + ((m + 1 : ℕ) : Ordinal) by
         norm_cast; omega, mul_add, mul_one]⟩

theorem comment1_downward_closed_subleading_pair :
    let L₁ : Set (List (Fin 3)) :=
      { u | ¬ ([2, 0] : List (Fin 3)) <+ u ∧ ¬ ([2, 1] : List (Fin 3)) <+ u }
    let L₂ : Set (List (Fin 3)) :=
      { u | ¬ ([1, 2] : List (Fin 3)) <+ u ∧ ¬ ([2, 1] : List (Fin 3)) <+ u }
    (∀ u v, v ∈ L₁ → u <+ v → u ∈ L₁) ∧
    (∀ u v, v ∈ L₂ → u <+ v → u ∈ L₂) ∧
    (∀ N : ℕ, langCountLen L₁ N = 2 ^ (N + 1) - 1 ∧ langCountLen L₂ N = 2 ^ (N + 1) - 1) ∧
    subwordOrdinal L₁ = ω ^ (ω + 1) ∧
    subwordOrdinal L₂ = ω ^ ω * 2 := by
 intro L1 L2
 let A01 : Set (List (Fin 3)) := { u | ∀ a ∈ u, a = 0 ∨ a = 1 }
 let A02 : Set (List (Fin 3)) := { u | ∀ a ∈ u, a = 0 ∨ a = 2 }
 let A2 : Set (List (Fin 3)) := { u | ∀ a ∈ u, a = 2 }
 have h5 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by
  rintro ⟨_ | _ | _ | _, h⟩; exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by omega]
 have h0 : (0 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by omega)
 have h4 : (0 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by omega)
 have h3 : (1 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by omega)
 have n2 {u} (hu : u ∈ A01) : (2 : Fin 3) ∉ u := fun m => (hu 2 m).elim h4.symm h3.symm
 have oC (u : List (Fin 3)) : u ∈ L1 ↔ ∃ v ∈ A01, ∃ w ∈ A2, v ++ w = u := by
  refine ⟨?_, fun ⟨v, hv, w, hw, e⟩ => e ▸ ?_⟩
  · induction u with
    | nil => exact fun _ => ⟨[], by simp [A01], [], by simp [A2], rfl⟩
    | cons a us ih =>
      rintro ⟨s0, s1⟩; obtain ⟨v, hv, w, hw, rfl⟩ := ih ⟨s0 ∘ .cons a, s1 ∘ .cons a⟩
      rcases h5 a with rfl | rfl | rfl
      · exact ⟨0 :: v, fun x m => (aE.mp m).elim Or.inl (hv x), w, hw, rfl⟩
      · exact ⟨1 :: v, fun x m => (aE.mp m).elim Or.inr (hv x), w, hw, rfl⟩
      · rcases v with _ | ⟨b, vs⟩
        · exact ⟨[], by simp [A01], 2 :: w, fun x m => (mem_cons.mp m).elim id (hw x), rfl⟩
        · exact False.elim ((hv b aC).elim
           (fun e => s0 (.cons_cons 2 (by rw [e]; exact .cons_cons 0 (fF _))))
           fun e => s1 (.cons_cons 2 (by rw [e]; exact .cons_cons 1 (fF _))))
  · have nO (c : Fin 3) (hc : c ≠ 2) (hs : [2, c] <+ v ++ w) : False := by
     obtain ⟨l, r, he, hl, hr⟩ := sublist_append_iff.mp hs
     rcases l with _ | ⟨x, _⟩
     · cases he; exact hc (hw c (hr.subset (by simp)))
     · exact n2 hv (hl.subset ((cons.inj (by simpa using he)).1 ▸ mem_cons_self))
    exact ⟨nO 0 h4, nO 1 h3⟩
 have tC (u : List (Fin 3)) : u ∈ L2 ↔ u ∈ A01 ∨ u ∈ A02 :=
  ⟨fun ⟨s1, s2⟩ => if hm : (2 : Fin 3) ∈ u then Or.inr fun a ha => (h5 a).elim Or.inl fun h =>
   h.elim (fun e => False.elim (by
    obtain ⟨l, r, rfl⟩ := append_of_mem hm; subst e
    exact (aP.mp ha).elim
     (fun m => s1 ((singleton_sublist.mpr m).append (.cons_cons 2 (fF _))))
     fun m => s2 ((dF l _).trans ((lU l).mpr
      (.cons_cons 2 (singleton_sublist.mpr ((aE.mp m).resolve_left h3))))))) Or.inr
   else Or.inl fun a ha => (h5 a).elim Or.inl fun h => h.elim Or.inr (False.elim ∘ hm ∘ (· ▸ ha)),
   fun h => h.elim (fun hu => ⟨mt (·.subset (by simp)) (n2 hu), mt (·.subset (by simp)) (n2 hu)⟩)
    fun hu => have n1 : (1 : Fin 3) ∉ u := fun m => (hu 1 m).elim h0.symm h3
     ⟨mt (·.subset (by simp)) n1, mt (·.subset (by simp)) n1⟩⟩
 have o1 := eC6 h0; have o2 := eC6 h4; have h7 := eD7 (2 : Fin 3); have h6 (N) := zQ h0 h4 h3 N
 refine ⟨fun _ _ h s => ⟨h.1 ∘ (·.trans s), h.2 ∘ (·.trans s)⟩,
  fun _ _ h s => ⟨h.1 ∘ (·.trans s), h.2 ∘ (·.trans s)⟩, fun N => ⟨?_, ?_⟩,
  aS ?_ ?_, aS ?_ ?_⟩
 · let xs := (range (N + 1)).flatMap fun k => (eB0 (0 : Fin 3) 1 k).map (· ++ aR (N - k) 2)
   rw [kC (xs := xs) (nN (fun k _ => (tK h0 k).1.map fun _ _ e => aij e rfl)
    (Pairwise.imp_of_mem (fun {i j} hi hj ne _ m1 m2 => by
     obtain ⟨u1, h1, rfl⟩ := aF.mp m1; obtain ⟨u2, h2, he⟩ := aF.mp m2
     have hc := aH (count (2 : Fin 3)) he
     have z1 : count (2 : Fin 3) u1 = 0 := jN.mpr (n2 ((tK h0 i).2.2 _ |>.mp h1).2)
     have z2 : count (2 : Fin 3) u2 = 0 := jN.mpr (n2 ((tK h0 j).2.2 _ |>.mp h2).2)
     dsimp only [aR] at hc; rw [jE, jE, z1, z2, crs, crs] at hc
     have := aM.mp hi; have := aM.mp hj; omega) dQ))
    (fun w => by
     simp only [xs, aQ, aM, aF, (tK h0 _).2.2, oC]
     exact ⟨fun ⟨k, hk, u, ⟨hl, hu⟩, e⟩ => e ▸
      ⟨by rw [length_append, length_replicate]; omega, u, hu, _, fun _ m =>
        eq_of_mem_replicate m, rfl⟩,
      fun ⟨hl, u, hu, v, hv, he⟩ => by
        subst he; have lL : u.length + v.length = N := by simpa using hl
        exact ⟨u.length, show u.length < N + 1 by omega, u, ⟨rfl, hu⟩, by
          dsimp only [aR]; rw [show N - u.length = v.length by omega, ← lH.mpr ⟨rfl, hv⟩]⟩⟩),
    length_flatMap, ← eB6 N]
   exact aH sum (jV fun k _ => (length_map _).trans (tK h0 k).2.1)
 · rw [← (h6 N).2.1]; exact kC (h6 N).1 fun w => ((h6 N).2.2 w).trans (and_congr_right' (tC w).symm)
 · rw [show L1 = langAppend A01 A2 from cZ oC]; simpa [show ordNAdd ω (1 : Ordinal) = ω + 1 by
    simpa [kG] using @uG 1 0 1 (by simp [one_lt_omega0])] using
    subwordOrdinal_langAppend_le_omega0_opow (a := ω) (b := 1) o1.le (by simpa using h7.le)
 · have h := vV (2 : Fin 3) (A := A01) (B := A2) (fun _ h => n2 h) fun u hu v hv =>
    (oC _).mpr ⟨u, hu, 2 :: v, fun x m => (aE.mp m).elim id (hv x), rfl⟩
   rwa [o1, h7, ← opow_add_one] at h
 · rw [show L2 = A01 ∪ A02 from cZ tC]
   exact (subwordOrdinal_union_le _ _).trans_eq (by rw [o1, o2]; simpa using (xQ 1).1)
 · have h :=
    zG (2 : Fin 3) (fun _ h => (tC _).mpr (Or.inl h)) (fun _ h => (tC _).mpr (Or.inr h)) (fun _ h =>
     n2 h) fun u hu x m => (mem_append.mp m).elim (hu x) fun h => Or.inr (by simpa using h)
   have h2 := (xQ 1).2; simp only [Nat.cast_one, mul_one] at h2; rw [o1, o2, h2] at h; simpa using h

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
    subwordOrdinal L₂ = ω ^ ω * 2 + ω := by
 intro L1 L2
 let B01 : Set (List (Fin 4)) := { u | ∀ a ∈ u, a = 0 ∨ a = 1 }
 let B02 : Set (List (Fin 4)) := { u | ∀ a ∈ u, a = 0 ∨ a = 2 }
 let B3 : Set (List (Fin 4)) := { u | ∀ a ∈ u, a = 3 }
 let BR : Set (List (Fin 4)) := { u | ∃ v ∈ B01, v ++ [2] = u }
 let BL : Set (List (Fin 4)) := { u | ∃ v ∈ B01, (2 : Fin 4) :: v = u }
 have h5 : (0 : Fin 4) ≠ 1 := Fin.ne_of_val_ne (by omega)
 have h6 : (0 : Fin 4) ≠ 2 := Fin.ne_of_val_ne (by omega)
 have h9 : (1 : Fin 4) ≠ 2 := Fin.ne_of_val_ne (by omega)
 have n2 {u} (hu : u ∈ B01) : (2 : Fin 4) ∉ u := fun m => (hu 2 m).elim h6.symm h9.symm
 have o1 := eC6 h5; have o2 := eC6 h6; have o3 := eD7 (3 : Fin 4)
 have oR : subwordOrdinal BR = ω ^ ω := (tP B01 [2]).trans o1
 have oL : subwordOrdinal BL = ω ^ ω := (kV
  { toFun := fun v : B01 => (⟨2 :: v.1, ⟨v.1, v.2, rfl⟩⟩ : BL)
    invFun := fun u : BL => ⟨u.1.tail, let ⟨v, hv, e⟩ := u.2; e ▸ hv⟩
    left_inv := fun _ => rfl
    right_inv := fun u => Subtype.ext (by obtain ⟨_, _, e⟩ := u.2; simp [← e]) }
  fun _ _ => cons_sublist_cons.symm).symm.trans o1
 have g0 : subwordOrdinal (BR ∪ BL) = ω ^ ω * 2 := aS
  ((subwordOrdinal_union_le _ _).trans_eq (by simpa [oR, oL] using (xQ 1).1)) (by
   let BL' : Set (List (Fin 4)) := { u ∈ BL | u ≠ [2] }
   obtain ⟨r0, w0, h0, t0⟩ := oK B01; have lP : subwordOrdinal BL' = ω ^ ω := aS
    ((oE fun _ h => h.1).trans_eq oL)
    (by have := w0; rw [← o1, ← t0]; exact eT (L := BL') r0
         (fun v => ⟨2 :: 0 :: v.1, ⟨0 :: v.1, fun x m =>
           (mem_cons.mp m).elim Or.inl (v.2 x), rfl⟩, by simp⟩)
         fun x y l s => zN w0 l (h0 y x (by simpa using s) fun e => yK w0 x (e ▸ l)))
   obtain ⟨rR, wR, hR, tR⟩ := oK BR; obtain ⟨rL, wL, hL, tL⟩ := oK BL'; have := wR; have := wL
   have h := eT (L := BR ∪ BL) (Sum.Lex rR rL)
    (fun s : BR ⊕ₗ BL' => Sum.casesOn (ofLex s) (fun u => ⟨u.1, Or.inl u.2⟩) fun v =>
      ⟨v.1, Or.inr v.2.1⟩)
    fun _ _ l s => by cases l with
     | inl h => exact zN wR h (hR _ _ s fun e => yK wR _ (e ▸ h))
     | inr h => exact zN wL h (hL _ _ s fun e => yK wL _ (e ▸ h))
     | sep a b =>
       obtain ⟨va, ha, ea⟩ := a.2; obtain ⟨⟨vb, _, eb⟩, ne⟩ := b.2
       change b.1 <+ a.1 at s; rw [← ea, ← eb] at s
       rcases vb with _ | ⟨_, _⟩; · exact ne eb.symm
       · cases tZ (c := (2 : Fin 4)) (u1 := []) (n2 ha) s
   have h2 :=
     (xQ 1).2; simp only [Nat.cast_one, mul_one] at h2; rw [type_sum_lex, tR, tL, oR, lP,
      h2] at h; simpa using h)
 have h4 (k : ℕ) (b : Ordinal) (hb : b < ω ^ ω) :
  ordNAdd (ω ^ ω * (k : Ordinal)) b = ω ^ ω * (k : Ordinal) + b := by
  simpa [kG] using kS ω 0 k (b := b)
   (by simpa using hb)
 refine ⟨fun u v hv s => ?_, fun u v hv s => hv.imp (fun h a m => h a (s.subset m))
  (·.imp (fun h a m => h a (s.subset m)) fun h a m => h a (s.subset m)),
  fun N => ⟨?_, ?_⟩, aS ?_ ?_, aS ?_ ?_⟩
 · rcases hv with h | ⟨w, hw, rfl | rfl⟩ | rfl
   · exact Or.inl fun a m => h a (s.subset m)
   · obtain ⟨l, r, rfl, hl, hr⟩ := sublist_append_iff.mp s
     exact (sublist_singleton.mp hr).elim (fun e => Or.inl fun a m => hw a (hl.subset (by
       simpa [e] using m)))
      fun e => e ▸ Or.inr (Or.inl ⟨l, fun a m => hw a (hl.subset m), Or.inl rfl⟩)
   · cases s with
     | cons _ h => exact Or.inl fun a m => hw a (h.subset m)
     | cons_cons _ h => exact Or.inr (Or.inl ⟨_, fun a m => hw a (h.subset m), Or.inr rfl⟩)
   · exact (sublist_singleton.mp s).elim (· ▸ Or.inl (by simp)) (Or.inr ∘ Or.inr)
 · rcases N with _ | _ | m
   · exact kC (nodup_singleton []) fun w => by cases w <;> simp [L1]
   · have ne {a b : Fin 4} (h : a.1 ≠ b.1) : ([a] : List (Fin 4)) ≠ [b] :=
      fun e => h (aH Fin.val (cons.inj e).1)
     refine kC (xs := [[0], [1], [2], [3]]) (by
      refine dM.mpr ⟨fun h => ?_, dM.mpr ⟨fun h => ?_, dM.mpr ⟨fun h => ?_, dV _⟩⟩⟩
      · simp only [mem_cons, not_mem_nil,
        or_false] at h; rcases h with h | h | h <;> exact ne (by simp) h
      · simp only [mem_cons, not_mem_nil,
        or_false] at h; rcases h with h | h <;> exact ne (by simp) h
      · exact ne (by simp) (List.mem_singleton.mp h)) fun w => ?_
     rcases w with _ | ⟨⟨a, ha⟩, _ | ⟨b, tl⟩⟩
     · simp [L1]
     · rcases a with _ | _ | _ | _ | a
       · simp [L1]
       · simp [L1]
       · simp [L1]
       · simp [L1]
       · omega
     · simp
   · have h1 := tK h5 (m + 2); have hm := tK h5 (m + 1)
     let b2 := (eB0 (0 : Fin 4) 1 (m + 1)).map (· ++ [2])
     let b3 := (eB0 (0 : Fin 4) 1 (m + 1)).map ((2 : Fin 4) :: ·)
     have nD : (eB0 (0 : Fin 4) 1 (m + 2) ++ (b2 ++ b3)).Nodup :=
      h1.1.append ((hm.1.map fun _ _ e => aij e rfl).append (hm.1.map cons_injective)
       fun _ x2 x3 => by
        obtain ⟨_ | ⟨c, _⟩, hu, rfl⟩ := aF.mp x2; · cases (hm.2.2 _ |>.mp hu).1
        obtain ⟨_, _, e⟩ := aF.mp x3; exact n2 (hm.2.2 _ |>.mp hu).2 ((cons.inj e).1 ▸ aC))
       fun w x1 x23 => (aP.mp x23).elim
        (fun x => by obtain ⟨_, _, rfl⟩ := mem_map.mp x; exact n2 (h1.2.2 _ |>.mp x1).2 (by simp))
        fun x => by obtain ⟨_, _, rfl⟩ := aF.mp x; exact n2 (h1.2.2 _ |>.mp x1).2 aC
     rw [if_neg (by omega), kC nD fun w => by
      simp only [b2, b3, aP, aF, h1.2.2, hm.2.2, L1, mem_ofPred]; exact ⟨fun h => by
       rcases h with ⟨l, r⟩ | ⟨v, ⟨l, r⟩, rfl⟩ | ⟨v, ⟨l, r⟩, rfl⟩
       · exact ⟨l, Or.inl r⟩
       · exact ⟨by simp [l], Or.inr (Or.inl ⟨v, r, Or.inl rfl⟩)⟩
       · exact ⟨by simp [l], Or.inr (Or.inl ⟨v, r, Or.inr rfl⟩)⟩,
       fun ⟨l, h⟩ => by
        rcases h with r | ⟨v, r, rfl | rfl⟩ | rfl
        · exact Or.inl ⟨l, r⟩
        · exact Or.inr (Or.inl ⟨v, ⟨by simp at l; omega, r⟩, rfl⟩)
        · exact Or.inr (Or.inr ⟨v, ⟨by simp at l; omega, r⟩, rfl⟩)
        · simp at l⟩]
     simp [b2, b3, h1.2.1, hm.2.1, Nat.pow_succ, Nat.mul_two, Nat.add_assoc]
 · rcases N with _ | k
   · exact kC (nodup_singleton []) fun w => by cases w <;> simp [L2]
   · obtain ⟨h8, hl0, g1⟩ := zQ h5 h6 h9 (k + 1)
     have nD := h8.append (dV (aR (k + 1) (3 : Fin 4))) fun _ m1 m2 => by
      have h3 : (3 : Fin 4) ∈ aR (k + 1) 3 := mem_replicate.mpr ⟨Nat.succ_ne_zero k, rfl⟩
      rcases ((g1 _).mp (mem_singleton.mp m2 ▸ m1)).2 with h | h <;>
       rcases h 3 h3 with e | e <;> cases e
     rw [if_neg (Nat.succ_ne_zero k), kC nD fun w => by
      simp only [aP, bC, g1, L2, mem_ofPred]
      refine ⟨fun h => h.elim (fun ⟨l, r⟩ => ⟨l, r.elim Or.inl (Or.inr ∘ Or.inl)⟩)
       fun e => e.symm ▸ ⟨length_replicate .., Or.inr (Or.inr fun _ m => eq_of_mem_replicate m)⟩,
       fun ⟨l, h⟩ => ?_⟩
      rcases h with r | r | r
      · exact Or.inl ⟨l, Or.inl r⟩
      · exact Or.inl ⟨l, Or.inr r⟩
      · exact Or.inr (lH.mpr ⟨l, r⟩),
      cQ, length_singleton, hl0]
     exact Nat.sub_add_cancel (tpp (k + 2))
 · rw [show L1 = (B01 ∪ (BR ∪ BL)) ∪ {[3]} from cZ fun u => by
     simp only [L1, B01, BR, BL, mem_union, cX, mem_ofPred]
     exact ⟨fun h => h.elim (.inl ∘ .inl) (·.elim
         (fun ⟨v, r, e⟩ => .inl (.inr (e.imp (⟨v, r, ·⟩) (⟨v, r, ·⟩)))) .inr),
       fun h => h.elim (·.elim .inl (·.elim (fun ⟨v, r, e⟩ => .inr (.inl ⟨v, r, .inl e⟩))
         fun ⟨v, r, e⟩ => .inr (.inl ⟨v, r, .inr e⟩))) (.inr ∘ .inr)⟩]
   refine ((oF _ _).trans (uQ ((oF B01 _).trans_eq (by rw [o1, g0])) (oH _).le)).trans_eq ?_
   rw [show (2 : Ordinal) = ((2 : ℕ) : Ordinal) by norm_cast, (xQ 2).1,
     show ((2 + 1 : ℕ) : Ordinal) = ((3 : ℕ) : Ordinal) by norm_cast]
   exact eJ (g := ω) 3 (one_lt_omega0.trans (by
     simpa using (opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0))
 · have h3 : ω ^ ω * 3 ≤ subwordOrdinal (B01 ∪ (BR ∪ BL)) := by
    have hs := uV (2 : Fin 4) 1 (L := B01 ∪ (BR ∪ BL)) sul sur
     (fun u hu => by simp [count_eq_zero.mpr (n2 hu)])
     fun _ (h : _ ∈ BR ∪ BL) => h.elim (fun ⟨_, _, e⟩ => by simp [← e]) fun ⟨_, _, e⟩ => by
       simp [← e]
    rw [o1, g0, show (2 : Ordinal) = ((2 : ℕ) : Ordinal) from rfl, (xQ 2).2] at hs
    simpa [show ((2 + 1 : ℕ) : Ordinal) = 3 by norm_cast] using hs
   refine (add_le_add h3 (oH [3]).symm.le).trans
    (uV (3 : Fin 4) 1 (A := B01 ∪ (BR ∪ BL)) (B := {[3]}) (fun u h => by
     rcases h with h | (⟨v, r, e⟩ | ⟨v, r, e⟩)
     · exact Or.inl h
     · exact Or.inr (Or.inl ⟨v, r, Or.inl e⟩)
     · exact Or.inr (Or.inl ⟨v, r, Or.inr e⟩))
     (fun _ h => Or.inr (Or.inr h)) (fun u h => by
      rw [jN.mpr fun m => by
       rcases h with h | (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
       · rcases h 3 m with e | e <;> cases e
       · rcases aP.mp m with m | m
         · rcases hv 3 m with e | e <;> cases e
         · cases bC.mp m
       · rcases aE.mp m with e | m
         · cases e
         · rcases hv 3 m with e | e <;> cases e]; omega)
     fun _ h => by simp [mem_singleton_iff.mp h])
 · rw [show L2 = (B01 ∪ B02) ∪ B3 from cZ fun _ => ⟨fun h => h.elim (Or.inl ∘ Or.inl) fun h =>
    h.elim (Or.inl ∘ Or.inr) Or.inr,
    fun h => h.elim (fun h => h.elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr)⟩]
   refine ((oF _ _).trans (uQ ((oF B01 B02).trans_eq (by rw [o1, o2])) o3.le)).trans_eq ?_
   rw [show ordNAdd (ω ^ ω) (ω ^ ω) = ω ^ ω * ((2 : ℕ) : Ordinal) by
     simpa [show ((1 + 1 : ℕ) : Ordinal) = 2 by norm_cast] using (xQ 1).1]
   simpa using eJ (g := ω) 2 (by
     simpa using (opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0)
 · have h12' : ω ^ ω * 2 ≤ subwordOrdinal (B01 ∪ B02) := by
    have hs := zG (2 : Fin 4) (L := B01 ∪ B02) sul sur
     (fun _ h => n2 h) fun u hu x m => (aP.mp m).elim (hu x) (Or.inr ∘ mem_singleton.mp)
    have h2 :=
      (xQ 1).2; simp only [Nat.cast_one, mul_one] at h2; rw [o1, o2,
       h2] at hs; simpa [show ((1 + 1 : ℕ) : Ordinal) = 2 by norm_cast] using hs
   exact (add_le_add h12' o3.symm.le).trans (zG 3
    (fun _ h => h.elim Or.inl (Or.inr ∘ Or.inl)) (fun _ => Or.inr ∘ Or.inr)
    (fun u h m => by rcases h with h | h <;> rcases h 3 m with e | e <;> cases e)
    fun u hu x m => (aP.mp m).elim (hu x) mem_singleton.mp)

end Mathoverflow237188

end
