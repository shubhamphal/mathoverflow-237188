# MathOverflow 237188: Computing the Subword Ordinal of a Rational Language

Lean 4 (`leanprover/lean4:v4.35.0-rc2`, Mathlib) formalization resolving
[MathOverflow question 237188](https://mathoverflow.net/questions/237188) (posed by Gro-Tsen),
*Computing the ordinal of a rational language well-partially-ordered by the subword relation*,
together with its two follow-up questions on word growth and subword-avoiding languages.

## Main Results

For a language `L` over a finite alphabet, `Mathoverflow237188.subwordOrdinal L` denotes the
de Jongh-Parikh maximal order type of `L` under scattered subword embedding `List.Sublist`.

- `Mathoverflow237188.mathoverflow_237188` and `Mathoverflow237188.primrec_computeDFAOrdinalCode`:
  an explicit total primitive recursive (hence `Computable`) algorithm mapping any finite DFA code
  `M : FinDFACode` to the unique `encodeONote` code of a Cantor-normal-form `ONote` representing
  `subwordOrdinal (dfaLanguage M)`, with NFA and finite-monoid code counterparts
  (`mathoverflow_237188_nfa`, `mathoverflow_237188_monoid`) and typed Mathlib transfers for `DFA`,
  `NFA`, finite monoids, and `RegularExpression` (`subwordOrdinal_mathlib_DFA`,
  `subwordOrdinal_mathlib_NFA`, `subwordOrdinal_mathlib_monoid`, `subwordOrdinal_mathlib_regex`).
- `Mathoverflow237188.subwordOrdinal_sccLang`, `Mathoverflow237188.subwordOrdinal_chainLang`, and
  `Mathoverflow237188.subwordOrdinal_nfaLang_eq`: the three-stage evaluation via strongly connected
  component letter-deletion rank (and subset dynamic programming `sccRankTable_eq`), the
  forest/greedy/clique triple characterization on condensed chains, and two-pointer merging and
  batch peeling of simple word products.
- `Mathoverflow237188.realizableSpectrum_eq`: over a finite alphabet of size `n >= 1`, the set of
  subword ordinals of finite-DFA languages is the full closed interval `[0, omega ^ (omega ^ (n - 1))]`
  (and `{0, 1}` for `n = 0`).
- `Mathoverflow237188.subwordOrdinal_avoiding_single` and
  `Mathoverflow237188.subwordOrdinal_avoiding_finite`: closed form for single-pattern avoidance and
  explicit product-DFA evaluation for finite-pattern avoidance.
- `Mathoverflow237188.comment1_equinumerous_gap`, `Mathoverflow237188.comment1_growth_near_full`,
  `Mathoverflow237188.comment1_full_growth_forces_top`,
  `Mathoverflow237188.comment1_polynomial_growth_bound`,
  `Mathoverflow237188.comment1_polynomial_growth_sharp`,
  `Mathoverflow237188.comment1_downward_closed_regular`,
  `Mathoverflow237188.comment1_downward_closed_subleading_pair`, and
  `Mathoverflow237188.comment1_downward_closed_multiplier_pair`: relationship between the word-growth
  census and `subwordOrdinal`, including equinumerous downward-closed regular pairs with distinct
  subleading exponents and distinct leading multipliers.

## Repository Layout

- `Mathoverflow237188.lean`: self-contained definitions and proofs (`0` `sorry`, standard axioms
  `propext`, `Classical.choice`, `Quot.sound`).
- `Challenge.lean` and `Solution.lean`: standalone statement module and solution import checked by
  `comparator.json` and `scripts/verify-comparator.sh`.
- `paper/mathoverflow_237188.tex` and `paper/mathoverflow_237188.pdf`: mathematical exposition and
  declaration map.
- `formalization.yaml`: Palomar `v0.4` metadata.

## Verification

```sh
lake build
./scripts/verify-comparator.sh
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache-2.0 (see `LICENSE`).
