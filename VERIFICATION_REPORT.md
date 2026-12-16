# Exact rays: Lean verification record

**16 December 2026 · Independent local supplement.** The baseline already had
arbitrary-premise strong completeness and compactness. The new result is a
different, checked proof of full representation and of those conclusions.
The original proofs are still in the integrated tree. No remote branch was
changed.

## 1. Scope and result

| Result | Mathematical proof in [the note](SIMPLIFIED_PROOF.md) | Lean 4 |
|---|---|---|
| Exact full representation for a domain-saturated source with an occurrence, given zeros at its cyclic nodes | Sections 5–9 | `Rays.full_of_zeros` |
| Same, given the original cycle instances | Sections 3–9 | `Rays.full_representation` |
| One saturated counterpair for arbitrarily many local premises | Section 2 | `Native.source_from_premises` |
| Strong local completeness, not just validity | Sections 1, 2, 9 | `Native.strong_completeness_simplified` |
| Finite consistency and full satisfiability | Sections 2, 9 | `Native.theory_iff_simplified` |
| Semantic compactness of satisfiability and of local consequence | Section 9 | `Native.actual_compactness_simplified` and `Native.local_consequence_compactness_simplified` |
| Formula-wise completeness (native and translated) | Section 9 | `Native.original_full_completeness_simplified` and `Native.full_iff_simplified` |

All rows were checked both in the combined project and in the extracted
source tree without the old global construction. Names omit the namespace
`Ockhamist`. Theorems about intermediate bundles have explicit mathematical
hypotheses. None remain as extra input to the final completeness or
compactness statements.

**What changed.** This is route A with the set-sized maximal-extension
strategy of C2. Instead of a long ordinal iteration we use a carrier of
natural-number tags, source points and their recorded pasts. Increasing a
level within the same node requires every colour in between. This is an
invariant of each copy and of unions; it forces room for a new level whenever
the branch is not already cofinal in colour. A cofinal branch either needs
no points or can use strictly larger nodes and reset the level. Consequently
maximizing sets of exact rays is legitimate. Simply putting a size cap on
an arbitrary extension process would not give this argument.

This does not prove the sharper simultaneous cardinal bounds of R291
(OU287.7). No particular stopping ordinal, countable-jumps bound, extra
form of LC, finiteness of the type space or closure under rules on open
premises is required. We did **not** implement a second refactor of the
address route (B), nor compare an unimplemented proof by estimated line
counts. Retaining the old route costs more in the combined checkout, but
offers a regression control. No abstract type-only, finite filtration or
mere dense-image argument is being claimed.

## 2. Version and comparison point

* Repository: [EgoFakeFantasy/Reynolds-Ockhamist-Full-Completeness-Lean](https://github.com/EgoFakeFantasy/Reynolds-Ockhamist-Full-Completeness-Lean/tree/b6067361d8d23ef65a99f59334891184ba771202).
  Baseline `main` at capture:
  `b6067361d8d23ef65a99f59334891184ba771202`. This is the base for
  the patch, not a claim that the supplement has been merged.
* `leanprover/lean4:v4.33.0-rc1`, Linux x86-64 release,
  `62eed1db4d67327ec8120be05f1a1b0847d74561`. Std, no mathlib.
  The toolchain was already present. Python 3 and a POSIX shell run the
  comparisons, not the proof.
* Sources checked for alignment: Reynolds (2003), *An Axiomatization of
  Prior’s Ockhamist Logic of Historical Necessity*, printed pp. 357–359,
  362; R291 (10 December 2026), the shorter accompanying account, and the
  actual Lean modules, especially [Native](Ockhamist/Native.lean),
  [Semantics](Ockhamist/Semantics.lean) and [Acceptance](Ockhamist/Acceptance.lean).
* Checkpoint 20 concerned individual formulas, including
  `Native.original_full_completeness`. The later baseline files
  [StrongCompactness](Ockhamist/StrongCompactness.lean),
  [StrongCompleteness](Ockhamist/StrongCompleteness.lean) and
  [StrongConsequences](Ockhamist/StrongConsequences.lean) already proved
  `actual_compactness`, `original_strong_completeness`,
  `local_consequence_compactness` and `consistent_iff_actually_satisfiable`.
  Their proofs were built and audited before adding this supplement. See the
  [original chronology](README.md#9-development-history). No original file
  under `Ockhamist/` was edited in the combined tree.

## 3. Exact statements

The following are signatures, with namespaces opened as in the files.
The expanded universe-printed types appear at the end of
`Replay/verified-axioms.log` in the delivery bundle.

```lean
Rays.full_of_zeros.{u} {M : Model.{u}} (sat : DomainSaturated M)
    (zeros : Rays.Zeros M) (seed : Occ M) :
    Nonempty (Rays.Exact M)

Rays.full_representation.{u} {M : Model.{u}} (sat : DomainSaturated M)
    (lc : ∀ p : Occ M, ∀ c : Cycle, Holds M c.schema p) (seed : Occ M) :
    Nonempty (Rays.Exact M)
```

`Zeros` asks for an occurrence at the same node with a zero parameter for
every occurrence in a self-reachable colour. The seed is explicit, as in
the old representation. It supplies a nonempty tree, and in the native
application it **is** the designated counterpair, not an assumption about
every possible frame. This proof does not silently call representation
on an empty source.

The new [`Exact` record](Ockhamist/RayRepresentation.lean) contains a
`Model.{u}`, proofs of fullness and domain saturation, a reading back to
`Occ M` preserving all formulas and onto the actual source occurrences,
and, for each of the three directions:

```lean
image : ∀ d p q, TypeRel d (theory (read p)) (theory q) ↔
  ∃ v, d.reach p v ∧ SameType (read v) q
```

Also exported are the injective order-preserving and reflecting old-point
map, downward closure, point valuations, equality of each old designated
history's **entire physical image** with a target history, and literal
reading of each old occurrence on that history. In contrast, the
conclusion of the old `Construction.full_representation` alone packaged
truth and type-surjectivity; the old development also had separate
preservation and image lemmas. The comparison of the two representation
roots below therefore does not exploit a weaker new conclusion.

In `Ockhamist.Native` the direct source and principal endpoints are:

```lean
source_from_premises.{u} (Γ : Fm → Prop) (a : Fm) (no : ¬FromPremises Γ a) :
    ∃ (M : Model.{u}) (d : Occ M), DomainSaturated M ∧ (∀ f, Γ f → Sat f d) ∧
      ¬Sat a d ∧ ∀ f, R f → ∀ p : Occ M, Sat f p

strong_completeness_simplified.{u} (Γ : Fm → Prop) (a : Fm) :
    FromPremises Γ a ↔ LocalEntails.{u} Γ a

theory_iff_simplified.{u} (Γ : Fm → Prop) :
    (∀ L : List Fm, (∀ a, a ∈ L → Γ a) → ¬R (Fm.allOf L).neg) ↔
      ActualSatisfiable.{u} Γ

actual_compactness_simplified.{u} (Γ : Fm → Prop) :
    ActualSatisfiable.{u} Γ ↔
      ∀ L : List Fm, (∀ a, a ∈ L → Γ a) → ActualSatisfiable.{u} (fun a => a ∈ L)

local_consequence_compactness_simplified.{u} (Γ : Fm → Prop) (a : Fm) :
    LocalEntails.{u} Γ a ↔ ∃ L : List Fm, (∀ b,b∈L → Γ b) ∧
      LocalEntails.{u} (fun b => b∈L) a

original_full_completeness_simplified.{u} (a : Fm) :
    R a ↔ ∀ (T : Tree.{u}) (V : Nat → T.Moment → Prop) (h : T.Hist) (x : T.Moment),
      h.val x → Actual T V a h x

full_iff_simplified.{u} (a : Fm) : R a ↔ FullValid.{u} a.tr
```

`Γ` is any predicate on native formulas; there is no enumeration hypothesis
on this predicate. On the left of local completeness there is one finite
list from `Γ` and an assumption-free `R`-proof of the implication. On the
right there are **all** trees of moment universe `u`, all point valuations,
all actual maximal chains, and all incident points, using the same pair for
the premises and conclusion. Existence in `ActualSatisfiable` is in that
same universe. The two-sorted factors are `Presentation.{u,u}` and the
new tag, past predicate, active point and target moment types stay in
`Type u`. The empty list has conjunction `¬(p₀ ∧ ¬p₀)`. Finite premise
fragments do not require finite models.

## 4. What depends on what

Arrows point from inputs to results. This is a guide to the proof, not
just an import graph. `Replay/ray-declarations.tsv` gives individual direct
edges, `ray-modules.tsv` counts the transitive use of each module by each
audited root and `ray-closures.tsv` gives the totals.

```text
native bundled completeness + finite_global + two-sorted ultraproduct
  → source_from_premises → one saturated pair + global R, hence LC
original LC + type compactness + finite guards
  → Construction.zero_from_original → Zeros
saturation + compact nodes + omitted_receiver + initial kernels
  → Stage.receiver → Prefix for each incident index
level_room + ordinary anchors / terminal test / strict anchors
  → Receiver.repair → Stage.packet → Stage.sweep → Stage.extend_once
exact_union + trace_maximal → compatibility of stages
  + extend_once + maximalSet → Stage.full_extension
start_stage + full_extension + exact reading → full_of_zeros
  + zero_from_original → Rays.full_representation
source_from_premises + Rays.full_representation + Native.sound
  → strong_completeness_simplified
    → native and translated validity, consistency and both compactness results
```

**Shared.** The bundled calculus, original full soundness, actual-semantics
translation, two-sorted transfer and saturation, compact type spaces, the
initial kernel, zero-segment proof, omitted receiver, local boundary and
cut facts remain. The zero argument already uses nested compact blocks and
finite, possibly overlapping requests. The existing compact-block lemma `dense_zero_of_no_interior`
is retained for that step. Neither a separate common refinement nor an extra Baire axiom was introduced. The new source proof
combines finite premise subsets with finite global theorem lists in
bundled factors; it does not use full factors or the old formula-wise
completeness proof.

**Removed from the new derivation, not deleted from the repository.**
No chain of global addresses, pure restarts, macro labelling or old
physical assembly is needed. `tools/compare-rays.py` rejects those old
modules, the old full/strong endpoints and their old source wrappers.
From `Jumps` it permits only the node representative and its supporting
facts. From `Macro` it permits `CyclicNode` and four elementary order
lemmas. From `AttachmentHist` it permits just `hist_nonempty` and
`hist_eq_of_sub`. `Native.bundled_complete`, `Native.sound`,
`Construction.zero_from_original`, the new source, sweep, strict
extension, maximal trace, union, termination and representation are
positively required in the strong theorem's actual dependency closure.

**Additional checked statements.** The no-bypass and packet-entry
theorems are stronger regressions, not hidden prerequisites of the
maximality argument. The maximality argument itself uses transitivity
proved by `trace_maximal`. The union of a chain of stages extending the
fixed start is sufficient there, even for a chain ordered only by
inclusion of rays. `Stage.limit_extends` separately handles a chain of
compatible extensions over each of its members.

## 5. Edge cases and fidelity checks

These checks combine the existing explicit countermodels with general
theorems about the exact construction. They are not claims to have
built a separate infinite example for every row.

| Potential mistake | Checked control |
|---|---|
| Treat a covering bundle as full | `Regression.Comb.distinguishing_formula` separates the infinite spine from the exiting histories. Section 1 of the proof explains the counterexample. |
| Stop at a zero slice with a higher part | `Prefix.endpoint_iff` requires no higher type **and** colour cofinality for exact future witnesses on the prefix itself; `Receiver.strict_cut` supplies the nonterminal branch. |
| Count a single occurrence of each colour as cofinality | `CofinalAt` quantifies after every point, strictly. `level_room` gives a fresh level whenever noncofinality demands a copy. |
| Assume a final point of an omitted history | `Stage.receiver` uses the least upper bound from `Canonical.omitted_receiver`; the bound need not be attained. The prefix may contain no point of its receiving node. |
| Assume a limit bundle full, or let a later chain bypass an attachment | `exact_union` proves a stage, not full coverage; `Stage.trace_maximal`, `Stage.no_delayed_bypass` and `Stage.entry` cover all actual histories, not only designated ones. No first new moment is used. |
| Confuse type self-flow with a time loop | `Prior.irrefl`, `Lt.irrefl` and `Lt.trans` give a strict physical order. A type may recur at distinct points. |
| Use only the chosen zero witness at a strict cut | `Receiver.cut` treats every good history separately; `Receiver.strict_cut` uses `zero_of_shared_above` on each shared higher anchor. |
| Lose a current alternative at a fresh point | `Graft.Supply.present`, `Stage.current_lift` and `Stage.image` preserve the whole family, and `Stage.truth` and `Stage.saturated` re-establish truth and saturation. |
| Lose the old tree or an old maximal chain | `Graft.below` computes precisely the past, `Stage.fresh_separate` separates packets, `Stage.preserved` gives literal labels, and `Stage.exhausted` checks the direct-or-strict-extension dichotomy. |
| Change the language, valuation or calculus | `Native.Fm` has only atoms, negation, conjunction and the three boxes. `Native.Base` and `Native.Derives` are unchanged. Future and past are strict. `Actual` uses point atoms and all incident actual histories. |
| Omit length one, repetitions, or switch the wrong history | `Native.NativeCycle` uses every positive length; `native_cycle_bridge` and `quoted_cycle` transfer the printed LC with history switching before the antecedent future, not the consequent future. The list of parameters is unrestricted. |
| Apply necessitation or IRR locally, or combine different histories | The unchanged fresh-atom IRR acts on theorems. `Native.LocalTests.open_irr_fails`, `open_future_necessitation_fails` and `different_histories_do_not_combine` remain in the combined audit. |

The detailed printed-system correspondence is in [VERIFY.md](VERIFY.md).
See [RayChecks](Ockhamist/RayChecks.lean) for the supplement's extra
regressions. `Native.finite_test` and `Native.source_exists_simplified`
also cover the negative-conjunction criterion, including the empty list.

## 6. Actual dependencies and source size

Entries in the next table are **old → new**. Direct edges are Lean's
`ConstantInfo.getUsedConstantsAsSet` on the compiled declaration, with
project modules identified by module of origin. Transitive closure includes
the root, private helpers, generated declarations and definitions; it does
not count Std or Lean internals. “Theorems” counts only constants whose
kind is theorem, including generated proofs. A line figure charges a whole
file if the closure touches any declaration in it; it is not a count of
the individual proof lines that were used.

| Endpoints compared | Project constants | Theorems | Modules touched | Whole-file lines | Import closure: modules / lines |
|---|---:|---:|---:|---:|---:|
| Full representation under LC | 1,246 → 728 | 711 → 411 | 62 → 42 | 6,613 → 5,048 | 71 / 7,594 → 101 / 11,280 |
| Direct native full validity | 2,042 → 1,509 | 1,121 → 810 | 88 → 69 | 9,472 → 8,023 | 88 / 9,472 → 102 / 11,426 |
| Translated full validity | 2,035 → 1,510 | 1,118 → 811 | 87 → 69 | 9,398 → 8,023 | 87 / 9,398 → 102 / 11,426 |
| Native strong completeness | 2,055 → 1,508 | 1,130 → 809 | 90 → 69 | 9,655 → 8,023 | 90 / 9,655 → 102 / 11,426 |
| Satisfiability compactness | 1,741 → 1,512 | 923 → 812 | 78 → 71 | 8,342 → 8,203 | 89 / 9,577 → 102 / 11,426 |

For representation, 490 constants are shared, 756 old-only, 238 new-only.
For strong completeness the counts are 1,284, 771 and 224 respectively.
The strong theorem therefore uses 547 fewer project constants (26.6%).
It is a **term-dependency** saving. Counts are for named roots, not a
claim of smallest possible proof or shorter kernel-checking time.

Comparing entire source trees, counting all lines in `Ockhamist/*.lean`,
including comments and blank lines, but not the root, audit or diagnostics:

| Tree | Modules | Lines |
|---|---:|---:|
| Original baseline | 92 | 9,906 |
| Combined, both routes | 103 | 11,575 |
| Added ray modules alone, including regressions | 11 | 1,669 |
| Standalone extraction, with regressions and no old global assembly | 72 | 7,617 |

The combined tree deliberately imports the original development to share
its definitions; `CompactRays` imports `StrongConsequences`. Thus the
combined import footprint **grows**, even though the new proof terms are
smaller. The extraction is a further check, not a cosmetic import count:
the old route and its theorems are absent from the files compiled there.
`tools/isolate-rays.py` checks blob hashes before truncating or redirecting
shared baseline files, asserts the old assembly is absent, verifies that
all eleven added modules are unchanged and starts a separate build with
no inherited project search path. The baseline tree includes the old
regression suite; the extraction includes the new regressions but not
that whole suite. These tree totals therefore describe the delivered
artifacts, not a normalized per-theorem comparison.

## 7. Reproduction and evidence

From the integrated `Project/` directory of the bundle, with the pinned
Lean distribution on `PATH`:

```sh
export LEAN_NUM_THREADS=1
sh verify-rays.sh
```

Use a fresh copy: this invokes the unchanged `sh verify-strong.sh`,
which runs `lake clean`, the original `sh verify.sh` and replay checks.
The normal entry points are still:

```sh
lake build
lake env lean --trust=0 Audit.lean
```

The extended script additionally re-elaborates each new module at trust
zero, then runs:

```sh
lake env lean --trust=0 tools/DependencyAudit.lean > .lake/ray-declarations.tsv
python3 tools/compare-rays.py
python3 tools/isolate-rays.py
```

To export another source-only copy, instead choose a **new** directory
name and run `python3 tools/isolate-rays.py --export ../Standalone-new`.
To check the already exported `Standalone/` directly, work in that
directory, not in `Project/`:

```sh
lake build
lake env lean --trust=0 Audit.lean
lake env leanchecker --fresh -v Ockhamist
lake env leanchecker -v Ockhamist
```

These are the observed successful results, not proposed tests:

| Run | Source gate | Lake jobs | Axiom reports | Project modules replayed | Fresh replay |
|---|---:|---:|---:|---:|---|
| Clean baseline, `sh verify-strong.sh` | 94 Lean files | 95 | 144 | 93 | Pass |
| Combined tree, `sh verify-rays.sh` | 105 Lean files | 106 | 196 | 104 | Pass |
| Isolated rebuild inside the same run | Separate source-exclusion checks | 75 | 53 | 73 | Pass |
| Repeated isolated build with source export | Same | 75 | 53 | 73 | Pass |

Axiom reports count emitted checks, not necessarily distinct names in
the historical list. The combined audit adds 52 checks. The isolated
audit also includes the shared bundled theorem. In addition to the
lake builds, the three existing strong modules and all eleven new
modules passed direct trust-zero elaboration in the combined run.
The source gate covers the project proof modules, root and audit, not
the separately run, non-imported Lean diagnostic. The original project
emits some lint warnings, not proof errors. The baseline run took
2m24.325s and the complete extended run 6m35.227s on this machine;
the second includes additional checks and a separate isolated build.
Those timings are **not** an estimate of comparative proof speed.

Selected verbatim audit lines:

```text
'Ockhamist.Native.original_strong_completeness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ockhamist.Native.actual_compactness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ockhamist.Rays.exact_union' does not depend on any axioms
'Ockhamist.Rays.Stage.no_delayed_bypass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ockhamist.Rays.Stage.sweep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ockhamist.Rays.Stage.full_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ockhamist.Rays.full_representation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ockhamist.Native.strong_completeness_simplified' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ockhamist.Native.actual_compactness_simplified' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The only reported foundational axioms are the three standard Lean ones
shown here, not additional axioms of the **object language**. No
`sorryAx` or project-level proof axiom was required. Fresh replay is
another initially empty Lean kernel environment, **not** a second,
independently implemented kernel. Kernel checking by itself does not
identify the intended historical question; the source and semantic
checks above address that separate issue.

In the archive, `Replay/baseline.log`, `baseline-axioms.log`,
`baseline-replay.log` and `manifest.before` concern the unmodified
baseline. `final-gate.log`, `verified-axioms.log` and
`strong-module-replay.log` cover the combined run. `final-isolated.log`,
`ray-isolated-axioms.log`, `ray-isolated-replay.log` and
`ray-isolated-sources.tsv` cover the repeated extraction and its SHA-256
manifest. The large direct-dependency table is machine-readable; its
first lines identify closure roots, followed by module, declaration
kind, name and zero or more direct project dependencies.

The fully applicable patch is supplied alongside both trees. On an
unmodified checkout **of the recorded commit**, the procedure is:

```sh
git apply --check /path/to/Ockhamist-Rays.patch
git apply /path/to/Ockhamist-Rays.patch
sh verify-rays.sh
```

No patch is needed when starting with the bundled `Project/`.
