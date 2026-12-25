# MechDesigAdjointfunctor

A Lean 4 / Mathlib formalization of the **fibre structure of the forgetful functor
`Q`** from incentive-compatible mechanisms to allocation rules, and of the adjunction
`T ⊣ Q` that packages it. The structure has two halves: the transfer is a function of
the allocation (the **Taxation Principle** of Hammond–Rochet) and only the rent is free
(Myerson's **Revenue Equivalence Theorem**, in the auction and Mirrlees settings).

- **Namespace:** `MechDesign`
- **Toolchain:** `leanprover/lean4:v4.35.0` (ported from v4.30.0 on 2026-11-25 to v4.36.0; moved back to v4.35.0 on 2026-11-27, the newest version Palomar's verifier supports)
- **Mathlib:** pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`, the `v4.35.0` tag (see `lakefile.toml` / `lake-manifest.json`)
- **Permitted axioms:** `propext`, `Quot.sound`, `Classical.choice`
- **License:** Apache-2.0

This repository follows the [Palomar](https://palomar-registry.org/) submission
layout: a small human-auditable statement surface (`Challenge.lean`), a proof
surface with identical signatures (`Solution.lean`), and the full development in
`MechDesigAdjointfunctor/`. `comparator.json` names the eight declarations that
Comparator checks are stated identically in both surfaces and proved with only
the permitted axioms.

---

## Repository structure

```
MechDesigAdjointfunctor.lean            root module, re-exports MechDesigAdjointfunctor.Basic
MechDesigAdjointfunctor/
├── Basic.lean                          re-exports the whole development
└── Lean/
    ├── Linters.lean                    @[needs_witness] / @[witness_for] attributes
    ├── Framework.lean                  Stages 1–3: mechanisms, the two thin categories,
    │                                   the elementary taxation principle
    ├── MyersonSetting.lean             auction environment: v(a,θ) = θ·a
    ├── MirrleesSetting.lean            taxation environment: v(y,θ) = θ·h(y) − g(y/θ)
    ├── MasterTheorem.lean              Stage 4: envelope theorem, regular subcategories,
    │                                   T ⊣ Q, the three parts of the Master Theorem
    ├── Corollaries.lean                Revenue Equivalence and the Mirrlees instance,
    │                                   vacuity theorems, the posted-price witness
    └── ProductDecomposition.lean       MechR ≌ AllocR × ℝ≥0 (the fibre as a rent ray), with
                                        revenue equivalence and T ⊣ Q read off it

Challenge.lean                          12 advertised statements, each with `sorry`
Solution.lean                           same 12 signatures, each delegated to a proof
comparator.json                         declarations Comparator must match
formalization.yaml                      registry metadata
scripts/                                verify-comparator.sh, validate-formalization.rb, landrun-wrapper.sh
docbuild/                               nested doc-gen4 project
```

---

## Module dependency graph

Solid arrows are Lean `import` edges within this development; every module also
imports Mathlib. `Challenge.lean` deliberately imports only the *setting*
modules, not `Corollaries`, keeping the audited surface small.

```mermaid
flowchart TD
    Linters["Linters.lean"]
    Framework["Framework.lean"]
    Myerson["MyersonSetting.lean"]
    Mirrlees["MirrleesSetting.lean"]
    Master["MasterTheorem.lean"]
    Corollaries["Corollaries.lean"]
    Basic["Basic.lean"]
    Challenge["Challenge.lean"]
    Solution["Solution.lean"]

    Linters --> Framework
    Framework --> Myerson
    Framework --> Mirrlees
    Framework --> Master
    Master --> Corollaries
    Myerson --> Corollaries
    Mirrlees --> Corollaries

    Framework --> Basic
    Master --> Basic
    Myerson --> Basic
    Mirrlees --> Basic
    Corollaries --> Basic

    Master --> Challenge
    Myerson --> Challenge
    Mirrlees --> Challenge
    Basic --> Solution

    Challenge -.->|"Comparator: identical statements"| Solution
```

**Layering, bottom to top**

| Layer | Module(s) | What it adds |
|---|---|---|
| Attributes | `Linters` | the linter machinery that makes `adj_T_Q`'s witness obligation load-bearing |
| Stages 1–3 | `Framework` | `Mechanism`, `ICIRMechanism` (IC + IR), `surplus`, the thin categories **Mech** / **Alloc**, and `taxationPrinciple_impl` — which needs **only IC** |
| Environments | `MyersonSetting`, `MirrleesSetting` | the two value functions and their calculus facts; both allocation spaces are `ℝ` |
| Stage 4 | `MasterTheorem` | the envelope theorem (`surplus_split`), the *regular* subcategories `AllocR` / `MechR` / `Mech₀`, the adjunction `TR ⊣ QR`, and Master Theorem 4.5 (i)–(iii) |
| Corollaries | `Corollaries` | `revenueEquivalence_impl` and `mirrlees_transferInvariance_impl` (one call, two value functions), plus `no_uniform_lipschitz` / `no_uniform_hW` and the posted-price witness object |
| Decomposition | `ProductDecomposition` | `equivProd : MechR ≌ AllocR × ℝ≥0` via `m ↦ (Q m, rent m)`; `Q` is the first projection and `T r = (r, 0)`. Advertised as result ⟨8⟩ (`productDecomposition`: the full and essentially-surjective halves, stated without the new definitions). Shows why `equivAllocMech₀` is only the `rent = 0` slice: `TshiftObj` builds a mechanism for every rent `c ≥ 0`, and `productFunctor_full` gives the product order |

---

## The twelve advertised results

All twelve are stated in [`Challenge.lean`](Challenge.lean) with full docstrings and
a `sorry`, and re-proved in [`Solution.lean`](Solution.lean) by delegating to the
corresponding `*_impl` declaration.

| # | Declaration | Kind | Source | `_impl` |
|---|---|---|---|---|
| 1 | `MechDesign.adj_T_Q` | `def` | Theorem 4.3 | `MasterTheorem.adj_T_Q_impl` |
| 2 | `MechDesign.masterTheorem_existence` | `theorem` | Theorem 4.5(i) | `MasterTheorem.masterTheorem_existence_impl` |
| 3 | `MechDesign.masterTheorem_isomorphism` | `theorem` | Theorem 4.5(ii) | `MasterTheorem.masterTheorem_isomorphism_impl` |
| 4 | `MechDesign.masterTheorem_transferInvariance` | `theorem` | Theorem 4.5(iii) | `MasterTheorem.masterTheorem_transferInvariance_impl` |
| 5 | `MechDesign.revenueEquivalence` | `theorem` | Myerson (1981) | `Corollaries.revenueEquivalence_impl` |
| 6 | `MechDesign.taxationPrinciple` | `theorem` | Mirrlees (1971); Hammond (1979); Rochet (1985) | `Framework.taxationPrinciple_impl` |
| 7 | `MechDesign.masterTheorem_rentExtraction` | `theorem` | Corollary 4.4 (cross-fiber) | `MasterTheorem.masterTheorem_rentExtraction_impl` |
| 8 | `MechDesign.productDecomposition` | `theorem` | `MechR ≌ AllocR × ℝ≥0` (full + essentially surjective) | `ProductDecomposition.productDecomposition_impl` |
| 9 | `MechDesign.auction_winProb_mono` | `theorem` | Myerson (1981): winning probability non-decreasing | `MonotoneResults.auction_winProb_mono` |
| 10 | `MechDesign.auction_payment_mono` | `theorem` | expected payment non-decreasing (`θ_min ≥ 0`) | `MonotoneResults.auction_payment_mono` |
| 11 | `MechDesign.auction_rent_mono` | `theorem` | rent non-decreasing (allocations `≥ 0`) | `MonotoneResults.auction_rent_mono` |
| 12 | `MechDesign.mirrlees_taxPaid_strictMono` | `theorem` | tax paid strictly increasing (`T′ > 0`) | `MonotoneResults.mirrlees_taxPaid_strictMono` |

Results 9–12 are elementary inequalities and use no category theory.

Result 7 is the one advertised statement whose proof *consumes* the adjunction
⟨1⟩: `T(r)` leaves the agent the least surplus at
every type among BIC-IR mechanisms whose allocation dominates `r`, obtained by
transposing the **Alloc**-morphism `r ⟶ Q(m)` (the bound `r.q ≤ q_m`) across
`Hom_{MechR}(T r, m) ≅ Hom_{AllocR}(r, Q m)`.

### How the results depend on each other

```mermaid
flowchart TD
    IC["IC: a field of ICIRMechanism"]
    TDA["transfer_depends_only_on_alloc"]
    TP["taxationPrinciple - result 6"]
    SS["surplus_split: the envelope theorem"]
    ETU["envelope_transfer_unique / mechIso_of_sameAlloc_sameRent"]
    MT4["Master Theorem 4.5 - results 2, 3, 4"]
    RE["revenueEquivalence - result 5"]
    MI["mirrlees_transferInvariance_impl - not advertised"]
    ADJ["adj_T_Q - result 1"]
    RX["masterTheorem_rentExtraction - result 7"]
    NU["no_uniform_lipschitz / no_uniform_hW"]

    IC --> TDA
    TDA --> TP
    IC --> SS
    SS --> ETU
    ETU --> MT4
    MT4 --> RE
    MT4 --> MI
    SS --> ADJ
    ADJ --> RX
    NU -.->|"motivates the subcategory restriction"| ADJ
```

- `IC` alone gives `transfer_depends_only_on_alloc`, hence `taxationPrinciple`
  (result 6): one mechanism, a tax schedule `T` with `t = T ∘ q`.
- `IC` plus the envelope theorem `surplus_split` gives Master Theorem 4.5
  (results 2–4), and `revenueEquivalence` (result 5) is its Myerson instance;
  `mirrlees_transferInvariance_impl` is the same call in the Mirrlees setting.
- `adj_T_Q` (result 1) is `TR ⊣ QR` on the regular subcategories `AllocR` /
  `MechR`; `no_uniform_lipschitz` is why it must be stated there rather than on
  all of **Mech**. Right-continuity of the allocation is not part of regularity:
  the envelope theorem holds for every monotone allocation, and `no_uniform_hW`
  shows it could not be assumed at every object anyway.
- `masterTheorem_rentExtraction` (result 7) transposes an **Alloc**-morphism
  across `adj_T_Q` to bound `V_{T(r)} ≤ V_m` across the whole up-set of `r` — the
  only advertised result that consumes the adjunction.

**Reading the graph**

- **The taxation principle ⟨6⟩ is cheap.** It quantifies over *one* mechanism and
  uses nothing but incentive compatibility: `transfer_depends_only_on_alloc`
  applies IC at two types with the same allocation, in both directions, and the
  transfers are pinned. No single crossing, no differentiability, no measure, no
  `θ_min > 0`. It is general in the allocation type `A`, so the same theorem
  posts a price list against winning probabilities in the auction setting.

- **Revenue equivalence ⟨5⟩ is expensive.** It quantifies over *two* mechanisms
  with the same allocation rule and the same boundary rent, and concludes they
  agree everywhere on `[θ_min, ∞)`. Its content is the envelope theorem
  `surplus_split` (Milgrom–Segal: MVT + squeeze), the whole of Stage 4.

- **The genuine unification** is between revenue equivalence *in the auction
  setting* and *in the taxation setting*: `revenueEquivalence_impl` and
  `mirrlees_transferInvariance_impl` are the **same call** to
  `masterTheorem_transferInvariance_impl`, differing only in the value function
  `v` and the term witnessing that `v` is differentiable in the type. Both
  allocation spaces are literally `ℝ`.

- **Common source of the two classical results.** The Taxation Principle ⟨6⟩ says the
  transfer is a function of the allocation (IC only, `transfer_depends_only_on_alloc`).
  Revenue equivalence ⟨5⟩ says the only freedom left is one constant, the rent
  (`surplus_split`). Together: the fibre `Q⁻¹(r)` is a ray indexed by rent `≥ 0`. The
  adjunction `T ⊣ Q` packages this (`T r` is the bottom of the ray, the counit removes the
  rent, `AllocR ≌ Mech₀` says a normalised mechanism is its allocation) but does not derive
  it: a Galois connection alone gives only `V_{TQm} ≤ V_m`, and equality up to a constant is
  the envelope formula.

- **The adjunction ⟨1⟩ is structure, not a lemma the corollaries consume.**
  Neither ⟨5⟩ nor ⟨6⟩ uses `adj_T_Q`; the categorical fact they do use is that an
  iso in **MechR** forces equal transfers. `adj_T_Q` is stated on the *regular*
  subcategories `AllocR` / `MechR` rather than all of **Mech** because
  `no_uniform_lipschitz` proves that the Lipschitz hypothesis of the
  envelope theorem, if quantified over every object of **Mech**, cannot be
  satisfied — the statement would be vacuous. `Corollaries.myersonAdjunction`
  instantiates it and `Corollaries.postedPriceObj` supplies an object, so the
  statement has content.

### The categorical picture

Three thin categories and two functors, all in `MasterTheorem.lean`:

- **`AllocR`** — regular monotone allocation rules; one morphism `r ⟶ r'` iff `r.q ≤ r'.q` pointwise.
- **`MechR`** — regular BIC-IR mechanisms; `m ⟶ m'` iff `q ≤ q'` and `V_m ≤ V_{m'}` on `[θ_min, ∞)`.
- **`Mech₀`** — the full subcategory of `MechR` on the zero-rent objects.

```mermaid
flowchart LR
    A["AllocR"]
    Z["Mech-zero: zero rent"]
    M["MechR"]
    A -->|"T: attach the envelope transfer"| M
    M -->|"Q: forget the transfer"| A
    A -->|"T-zero: an equivalence"| Z
    Z -->|"inclusion: full subcategory"| M
```

`T ⊣ Q` (`adj_T_Q`) is a **coreflection**: the unit `η_r : r ⟶ Q(T r)` is the
identity (`Q ∘ T = 1` on the nose, by structure eta on `MonotoneAlloc`), so `T`
is fully faithful. The counit `ε_m : T(Q m) ⟶ m` strips the rent, and
`isIso_counit_iff_zeroRent` proves it is invertible **exactly** when
`V_m(θ_min) = 0`. Corestricted to zero rent, `T` becomes an equivalence
`equivAllocMech₀ : AllocR ≌ Mech₀` — a normalised regular mechanism *is* its
allocation rule. That equivalence is the fibre structure in its strongest form: it
carries both halves, "the transfer is a function of the allocation" (`taxationPrinciple`
⟨6⟩, one object, IC alone) and "only the rent is free" (revenue equivalence ⟨5⟩), and so
it needs regularity and the whole of Stage 4.

### The taxation principle in category theory

Both headline results say *the transfer is the allocation plus a constant*, and
in this repo both are derived as factorization statements — but over two
different maps, one nested in the other.

**Step 1 — the taxation principle: factor `t` through `q`.** Fix one mechanism
`m` and read its allocation `q` as a map `[θ_min, ∞) → A` and its transfer `t` as
a map `[θ_min, ∞) → ℝ`. `transfer_depends_only_on_alloc` (`Framework.lean`) applies
IC in both directions at any two types with `q θ = q θ'` and concludes
`t θ = t θ'`: `t` is constant on the fibers of `q`. Categorically `t`
coequalizes the kernel pair of `q|_{[θ_min,∞)}`, so it factors uniquely through
the epi part of `q`'s epi–mono factorization. That factor is the tax schedule:
`taxSchedule` is the induced map on `im q`, `taxSchedule_apply` the commuting
triangle `t = taxSchedule ∘ q`, and `taxSchedule_unique` its uniqueness there
(`taxationPrinciple_impl`, result ⟨6⟩). Cost: IC, nothing else — the statement is
generic in `A`, so the same factorization posts a price list against winning
probabilities in the auction setting.

**Step 2 — revenue equivalence: identify the fiber of the functor `Q`.** Now fix
an allocation object `r` and look at the fiber `Q⁻¹(r) ⊆ MechR` — the mechanisms
whose allocation functor-image is `r`, *across objects* this time.
`envelope_transfer_shift` (`MasterTheorem.lean`) computes every object of that
fiber as `t = t*_r − V₀`, the envelope transfer `t*_r` shifted down by the
boundary rent; `T_initial` makes `T(r)` (rent `0`) the initial object; and
`mechIso_of_sameAlloc_sameRent` shows two objects with equal `V₀` are isomorphic.
`transfer_eq_of_iso` turns that iso — an iso in a thin category is just a pair of
arrows — into pointwise-equal transfers on `[θ_min, ∞)`
(`masterTheorem_transferInvariance_impl`, result ⟨4⟩; `revenueEquivalence_impl`,
result ⟨5⟩). So the fiber is the poset of admissible boundary rents with `T(r)` at
the bottom, and revenue equivalence is: *same rent ⟹ same object ⟹ same
transfer*. Cost: IC **plus** the envelope theorem `surplus_split`, i.e. all of
Stage 4.

**Step 3 — normalise and the schedule becomes an equivalence.** Setting `V₀ = 0`
picks out the initial object of each fiber; assembling these is exactly the
corestriction `AllocR ≌ Mech₀` (`equivAllocMech₀`). On normalised mechanisms `Q`
is not merely faithful but invertible — the strongest form of "a mechanism is its
schedule" — but this is Step 1's factorization *plus* the whole of Step 2, so it
costs what revenue equivalence costs.

Two remarks on what is and isn't used:

- **The adjunction `adj_T_Q` ⟨1⟩ is not consumed by either derivation.** The
  categorical fact both steps rely on is `transfer_eq_of_iso` — a statement about
  the hom-sets of **MechR** — not about `T ⊣ Q`.
- **The genuine identity is between the two settings of Step 2**, not between
  Steps 1 and 2: `revenueEquivalence_impl` and `mirrlees_transferInvariance_impl`
  are the same call to `masterTheorem_transferInvariance_impl`, differing only in
  the value function `v`.

**What consuming the adjunction adds.** Steps 1–3 use only that an iso in
**MechR** equalizes transfers. `adj_T_Q` gives a sharper, *cross-fiber*
statement. In these thin categories the hom-set bijection
`Hom_{MechR}(T r, m) ≅ Hom_{AllocR}(r, Q m)` is an iff of `Prop`s, and a morphism
`r ⟶ Q m` in **AllocR** is just the pointwise bound `r.q ≤ q_m`. Transposing it
yields a morphism `T(r) ⟶ m` whose surplus component is `V_{T(r)} ≤ V_m` on
`[θ_min, ∞)` — for **every** regular admissible `m` whose allocation *dominates*
`r`, not only for `q_m = r.q`. So `T(r)` is the pointwise surplus-minimal
point of the whole order-filter above `r`. This does not make it revenue-maximal
there: the transfer is `v (q θ) θ - V θ`, and a larger allocation can raise the
first term too. Only within one fiber, where that term is fixed, does least
surplus mean largest transfer. This is
`Tmech_surplus_le_of_alloc_le` (`MasterTheorem.lean`), proved by one application
of `Adjunction.homEquiv` — advertised as result ⟨7⟩,
`masterTheorem_rentExtraction`, the only one of the eight whose proof consumes
`adj_T_Q`. `envelope_transfer_le_via_adj` is the transfer form.
Fiberwise initiality (`T_initial`, `Tmech_surplus_le`) is the `q_m = r.q` special
case. The counit's direction — `ε_m : T(Q m) ⟶ m` and not the reverse, so `T` is
the *left* adjoint — is where IR enters: `V_m(θ_min) ≥ 0 = V_{T(Q m)}(θ_min)`, and
`isIso_counit_iff_zeroRent` makes `Mech₀` exactly the locus where `ε` is
invertible.

| statement | quantifier | needs |
|---|---|---|
| `t` factors through `q` (`taxSchedule`) | fibers of `q`, one object | IC |
| fiber of `Q` over `r` is a rent-family (`T_initial`, `mechIso_of_sameAlloc_sameRent`) | objects with `Q m = r` | IC + envelope theorem |
| `T(r)` is surplus-minimal above `r` (`Tmech_surplus_le_of_alloc_le`) | objects with `r.q ≤ q_m` | the row above, via `adj_T_Q` |
| `AllocR ≌ Mech₀` (`equivAllocMech₀`) | all normalised objects | the rent-family row, plus normalisation |

---

## Building and verifying

```bash
lake exe cache get
lake build                       # builds MechDesigAdjointfunctor, Challenge, Solution
lake build Challenge Solution    # just the audited surfaces

ruby scripts/validate-formalization.rb   # rejects leftover TEMPLATE sentinels
./scripts/verify-comparator.sh           # pinned Comparator + lean4export + NanoDa under Landrun
```

`verify-comparator.sh` requires Linux with Git, Go, Ruby, Rust/Cargo, Python 3
and a working Landrun sandbox. `enable_nanoda: true` in `comparator.json` turns
on the independent NanoDa replay of the export.

Optional documentation build:

```bash
(cd docbuild && lake build MechDesigAdjointfunctor:docs)
```

---

## Verification (2026-11-25, Lean v4.36.0; not yet repeated on v4.35.0)

> **Superseded:** this section describes the run on Lean v4.36.0. The repository is now on v4.35.0 and builds there (`lake build`, all targets), but `lake check` and `lake comparator` have not been rerun on it.

Run with [check-lean-claim](https://github.com/AdemBenAbdallah/check-lean-claim) tools (`lake check`, `lake comparator`) in Lean's sandbox. Full table: [`VERIFICATION.md`](VERIFICATION.md).

- `lake build` of all targets passes.
- `lake check` on the proof development and `Solution`: axioms are only `propext`, `Quot.sound`, `Classical.choice`.
- `lake comparator --paranoid` on the twelve advertised statements: accepted by the Lean kernel, the paranoid Lean checker, lean4lean, nanoda, con-leche and con-ron. Each statement also passes alone (closure about 36,500 declarations; the taxation principle alone: 6,479).
- Known limits: `lake check` cannot take `Challenge` as a default target (it has `sorry` and the same names as `Solution`), so `check.sh` as shipped reports question 1 as FAIL for that reason. nanoda overflows its stack on the whole-project export (404,525 declarations), but accepts the statement closures. `Challenge.lean` was written by the author of the proofs, so the comparison checks the match and not the independence of the statements.

---

## Relation to `MechDesigAdjointfunctor.lean`

This repository is not just a repackaging of the development in `MechDesigAdjointfunctor.lean`. As of 2026-11-01 it is ahead of it in content
and behind it in Lean version:

- It states the adjunction `T ⊣ Q` on the regular subcategories `AllocR` / `MechR`. The version on all of **Mech** (the one in the other
  repository) carries hypotheses that cannot hold for Myerson (`Corollaries.no_uniform_lipschitz`, `Corollaries.no_uniform_hW`), so it is vacuous
  there. Checked 2026-11-01: this commit builds on v4.30 and those two theorems use only `propext`, `Classical.choice`, `Quot.sound`.
- The other repository has the Lean v4.35 and module-system port, and fixed descriptions of the adjunction direction. This one was ported to
  Lean v4.36.0 on 2026-11-25, moved back to v4.35.0 on 2026-11-27, and now uses the module system as well (every `.lean` file has `module`, `public import` and
  `@[expose] public section`; the linter file is a `public meta section`). Porting this repository's regular-subcategory results there is open in that repository's `TODO.md` (D22).
- This repository has never been submitted to Palomar (`formalization.yaml` still holds `TEMPLATE` values).

## Submission

1. Commit the tree; take the full 40-character SHA.
2. Update `formalization.yaml` (`review.status`, reviewers) if the review state has changed.
3. Open <https://submit.palomar-registry.org/> and enter the SHA.

Submit only as a responsible author/maintainer of the formalization, or with
their approval.

---

## References

- R. B. Myerson, *Optimal Auction Design*, Mathematics of Operations Research 6(1):58–73, 1981. [DOI:10.1287/moor.6.1.58](https://doi.org/10.1287/moor.6.1.58)
- J. A. Mirrlees, *An Exploration in the Theory of Optimum Income Taxation*, Review of Economic Studies 38(2):175–208, 1971. [DOI:10.2307/2296777](https://doi.org/10.2307/2296777)
- P. J. Hammond, *Straightforward Individual Incentive Compatibility in Large Economies*, Review of Economic Studies 46(2):263–282, 1979.
- J.-C. Rochet, *The Taxation Principle and Multi-Time Hamilton–Jacobi Equations*, Journal of Mathematical Economics 14(2):113–128, 1985.
- J. G. Riley and W. F. Samuelson, *Optimal Auctions*, American Economic Review 71(3):381–392, 1981.
- P. Milgrom and I. Segal, *Envelope Theorems for Arbitrary Choice Sets*, Econometrica 70(2):583–601, 2002.
- S. Mac Lane, *Categories for the Working Mathematician*, Springer-Verlag, 1978.
