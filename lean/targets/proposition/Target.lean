import Mathlib

/-
Copyright 2026 javadnoorb and contributors.
SPDX-License-Identifier: Apache-2.0
License text at https://www.apache.org/licenses/LICENSE-2.0

Adapted from YangMillsTarget v6 by javadnoorb and contributors.
Snapshot 9bc1ca18f0670d6d80c020e516c65c34e156b1af
https://github.com/javadnoorb/yang-mills-lean/tree/9bc1ca18f0670d6d80c020e516c65c34e156b1af
Claude Code agents drafted the upstream statement and Lean under the maintainer's direction.

Wightman and WilsonLattice derive from PublicTheory.lean and PublicWilson.lean.
Continuation derives from ten definitions of ChallengeSpec.lean.
These files derive from the Apache-2.0 OpenAI Yang–Mills source distribution.
https://github.com/yang-mills-group/OpenAI-YM-20261028/tree/3456e5e75cf8d4cd558955a5c7638fba2d68f464
Its NOTICE credits earlier challenge and solution sources at
eea94292e31734d46498be7836d7e8fa50ca8cd2.

This adaptation combines the five modules, qualifies names, spells out parameters
and registers projection instances directly. See the upstream NOTICE and LICENSE.
-/

open MeasureTheory Set Function Filter TopologicalSpace

open scoped Topology BigOperators ContDiff

-- YangMillsTarget/Wightman.lean

open scoped InnerProductSpace Matrix.Norms.Frobenius in
abbrev YangMillsV6.UnitaryRepresentation (n : ℕ) := Matrix.unitaryGroup (Fin (n + 1)) ℂ

open scoped InnerProductSpace Matrix.Norms.Frobenius in
structure YangMillsV6.GaugeGroup where
  n : ℕ
  image : Subgroup (YangMillsV6.UnitaryRepresentation n)
  imageClosed : IsClosed (image : Set (YangMillsV6.UnitaryRepresentation n))
  lieAlgebra : Submodule ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
  generates : ∀ X,
    X ∈ lieAlgebra ↔
      ∀ t : ℝ, NormedSpace.exp (t • X) ∈
        Set.range (fun u : image ↦ (u.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))

open scoped InnerProductSpace Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.GaugeGroup.IsSimple (gauge : YangMillsV6.GaugeGroup) : Prop :=
  (∃ X ∈ gauge.lieAlgebra, ∃ Y ∈ gauge.lieAlgebra,
    X * Y - Y * X ≠ 0) ∧
  ∀ ideal : Submodule ℝ (Matrix (Fin (gauge.n + 1)) (Fin (gauge.n + 1)) ℂ),
    ideal ≤ gauge.lieAlgebra →
    (∀ X ∈ gauge.lieAlgebra, ∀ Y ∈ ideal, X * Y - Y * X ∈ ideal) →
    ideal = ⊥ ∨ ideal = gauge.lieAlgebra

open scoped InnerProductSpace Matrix.Norms.Frobenius in
abbrev YangMillsV6.Axis := Fin 4

open scoped InnerProductSpace Matrix.Norms.Frobenius in
abbrev YangMillsV6.SpaceAxis := Fin 3

open scoped InnerProductSpace Matrix.Norms.Frobenius in
abbrev YangMillsV6.timeAxis : YangMillsV6.Axis := Fin.last 3

open scoped InnerProductSpace Matrix.Norms.Frobenius in
abbrev YangMillsV6.Spacetime := EuclideanSpace ℝ YangMillsV6.Axis

open scoped InnerProductSpace Matrix.Norms.Frobenius in
abbrev YangMillsV6.Space := EuclideanSpace ℝ YangMillsV6.SpaceAxis

open scoped InnerProductSpace Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.time (x : YangMillsV6.Spacetime) : ℝ := x YangMillsV6.timeAxis

open scoped InnerProductSpace Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.spatial (x : YangMillsV6.Spacetime) : YangMillsV6.Space :=
  WithLp.toLp 2 fun i ↦ x i.castSucc

open scoped InnerProductSpace Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.forwardCone : Set YangMillsV6.Spacetime := {x | ‖YangMillsV6.spatial x‖ ≤ YangMillsV6.time x}

open scoped InnerProductSpace Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.minkowskiSquare (x : YangMillsV6.Spacetime) : ℝ := YangMillsV6.time x ^ 2 - ‖YangMillsV6.spatial x‖ ^ 2

open scoped InnerProductSpace Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.spacelike : Set YangMillsV6.Spacetime := {x | YangMillsV6.minkowskiSquare x < 0}

open scoped InnerProductSpace Matrix.Norms.Frobenius in
abbrev YangMillsV6.TestFunction := SchwartzMap YangMillsV6.Spacetime ℂ

open scoped InnerProductSpace Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.conjugateTest : YangMillsV6.TestFunction →L[ℝ] YangMillsV6.TestFunction :=
  SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)

open scoped InnerProductSpace Matrix.Norms.Frobenius in
structure YangMillsV6.HilbertSpace where
  carrier : Type
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace ℂ carrier]
  [completeSpace : CompleteSpace carrier]

open scoped InnerProductSpace Matrix.Norms.Frobenius in
noncomputable instance YangMillsV6.HilbertSpace.normedAddCommGroupInstance (H : YangMillsV6.HilbertSpace) : NormedAddCommGroup H.carrier := H.normedAddCommGroup

open scoped InnerProductSpace Matrix.Norms.Frobenius in
noncomputable instance YangMillsV6.HilbertSpace.innerProductSpaceInstance (H : YangMillsV6.HilbertSpace) : InnerProductSpace ℂ H.carrier := H.innerProductSpace

open scoped InnerProductSpace Matrix.Norms.Frobenius in
noncomputable instance YangMillsV6.HilbertSpace.completeSpaceInstance (H : YangMillsV6.HilbertSpace) : CompleteSpace H.carrier := H.completeSpace

open scoped InnerProductSpace Matrix.Norms.Frobenius in
abbrev YangMillsV6.HilbertSpace.Operator (H : YangMillsV6.HilbertSpace) := H.carrier →L[ℂ] H.carrier

open scoped InnerProductSpace Matrix.Norms.Frobenius in
structure YangMillsV6.FieldLabels where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module ℂ carrier]

open scoped InnerProductSpace Matrix.Norms.Frobenius in
noncomputable instance YangMillsV6.FieldLabels.addCommGroupInstance (L : YangMillsV6.FieldLabels) : AddCommGroup L.carrier := L.addCommGroup

open scoped InnerProductSpace Matrix.Norms.Frobenius in
noncomputable instance YangMillsV6.FieldLabels.moduleInstance (L : YangMillsV6.FieldLabels) : Module ℂ L.carrier := L.module

open scoped InnerProductSpace Matrix.Norms.Frobenius in
structure YangMillsV6.FieldSystem (H : YangMillsV6.HilbertSpace) (Labels : YangMillsV6.FieldLabels) where
  domain : Submodule ℂ H.carrier
  vacuum : domain
  field : Labels.carrier →ₗ[ℂ]
    YangMillsV6.TestFunction →ₗ[ℂ] (domain →ₗ[ℂ] domain)

open scoped InnerProductSpace Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.FieldSystem.vector
    {H : YangMillsV6.HilbertSpace} {Labels : YangMillsV6.FieldLabels} (fields : YangMillsV6.FieldSystem H Labels) :
    List (Labels.carrier × YangMillsV6.TestFunction) → fields.domain
  | [] => fields.vacuum
  | letter :: word => fields.field letter.1 letter.2 (fields.vector word)

open scoped InnerProductSpace Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.FieldSystem.vacuumExpectation
    {H : YangMillsV6.HilbertSpace} {Labels : YangMillsV6.FieldLabels} (fields : YangMillsV6.FieldSystem H Labels) {n : ℕ}
    (labels : Fin n → Labels.carrier) (tests : Fin n → YangMillsV6.TestFunction) : ℂ :=
  inner ℂ fields.vacuum.1
    (fields.vector (List.ofFn fun i ↦ (labels i, tests i))).1

open scoped InnerProductSpace Matrix.Norms.Frobenius in
structure YangMillsV6.FieldSystem.DomainAxioms
    {H : YangMillsV6.HilbertSpace} {Labels : YangMillsV6.FieldLabels} (fields : YangMillsV6.FieldSystem H Labels) : Prop where
  normalizedVacuum : ‖fields.vacuum.1‖ = 1
  denseDomain : Dense (fields.domain : Set H.carrier)
  cyclicVacuum : fields.domain =
    Submodule.span ℂ (Set.range fun word ↦ (fields.vector word).1)
  tempered (label : Labels.carrier) (state : fields.domain) :
    Continuous fun test ↦ (fields.field label test state).1

open scoped InnerProductSpace Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.FieldSystem.AdjointAxiom
    {H : YangMillsV6.HilbertSpace} {Labels : YangMillsV6.FieldLabels} (fields : YangMillsV6.FieldSystem H Labels)
    (adjointLabel : Labels.carrier →ₛₗ[starRingEnd ℂ] Labels.carrier) : Prop :=
  ∀ label test (left right : fields.domain),
    inner ℂ (fields.field label test left).1 right.1 =
      inner ℂ left.1
        (fields.field (adjointLabel label) (YangMillsV6.conjugateTest test) right).1

open scoped InnerProductSpace Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.FieldSystem.SpacelikeSeparated (left right : YangMillsV6.TestFunction) : Prop :=
  ∀ x ∈ tsupport left, ∀ y ∈ tsupport right, x - y ∈ YangMillsV6.spacelike

open scoped InnerProductSpace Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.FieldSystem.LocalCommutativity
    {H : YangMillsV6.HilbertSpace} {Labels : YangMillsV6.FieldLabels} (fields : YangMillsV6.FieldSystem H Labels) : Prop :=
  ∀ leftLabel rightLabel leftTest rightTest,
    YangMillsV6.FieldSystem.SpacelikeSeparated leftTest rightTest →
    ∀ state : fields.domain,
      fields.field leftLabel leftTest
          (fields.field rightLabel rightTest state) =
        fields.field rightLabel rightTest
          (fields.field leftLabel leftTest state)

open scoped InnerProductSpace Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.FieldSystem.Faithful
    {H : YangMillsV6.HilbertSpace} {Labels : YangMillsV6.FieldLabels} (fields : YangMillsV6.FieldSystem H Labels) : Prop :=
  ∀ label : Labels.carrier, label ≠ 0 →
    ∃ test : YangMillsV6.TestFunction, fields.field label test ≠ 0

open scoped InnerProductSpace Matrix.Norms.Frobenius in
structure YangMillsV6.TranslationAction (H : YangMillsV6.HilbertSpace) where
  operator : YangMillsV6.Spacetime → H.Operator
  identity : operator 0 = ContinuousLinearMap.id ℂ _
  add (x y : YangMillsV6.Spacetime) :
    (operator x).comp (operator y) = operator (x + y)
  unitary (x : YangMillsV6.Spacetime) (state : H.carrier) :
    ‖operator x state‖ = ‖state‖
  stronglyContinuous (state : H.carrier) :
    Continuous fun x ↦ operator x state

open scoped InnerProductSpace Matrix.Norms.Frobenius in
structure YangMillsV6.EnergyMomentumMeasure (H : YangMillsV6.HilbertSpace) where
  projection : Set YangMillsV6.Spacetime → H.Operator
  empty : projection ∅ = 0
  univ : projection Set.univ = ContinuousLinearMap.id ℂ _
  intersection {left right : Set YangMillsV6.Spacetime} :
    MeasurableSet left → MeasurableSet right →
      (projection left).comp (projection right) = projection (left ∩ right)
  selfAdjoint {region : Set YangMillsV6.Spacetime} :
    MeasurableSet region →
      (projection region).adjoint = projection region
  countablyAdditive (regions : ℕ → Set YangMillsV6.Spacetime)
      (measurable : ∀ i, MeasurableSet (regions i))
      (disjoint : Pairwise (Disjoint on regions)) (state : H.carrier) :
    HasSum (fun i ↦ projection (regions i) state)
      (projection (⋃ i, regions i) state)
  diagonal : H.carrier → Measure YangMillsV6.Spacetime
  finite (state : H.carrier) : IsFiniteMeasure (diagonal state)
  diagonalIdentity {region : Set YangMillsV6.Spacetime} (measurable : MeasurableSet region)
      (state : H.carrier) :
    ↑((diagonal state).real region) =
      inner ℂ state (projection region state)

open scoped InnerProductSpace Matrix.Norms.Frobenius in
noncomputable instance YangMillsV6.EnergyMomentumMeasure.finiteInstance {H : YangMillsV6.HilbertSpace} (μ : YangMillsV6.EnergyMomentumMeasure H) (v : H.carrier) : IsFiniteMeasure (μ.diagonal v) := μ.finite v

open scoped InnerProductSpace Matrix.Norms.Frobenius in
abbrev YangMillsV6.ProperLorentz := {g : (YangMillsV6.Spacetime →L[ℝ] YangMillsV6.Spacetime)ˣ //
  LinearMap.det g.val.toLinearMap = 1 ∧
  (∀ x, YangMillsV6.minkowskiSquare (g.val x) = YangMillsV6.minkowskiSquare x) ∧
  (∀ x, g.val x ∈ YangMillsV6.forwardCone ↔ x ∈ YangMillsV6.forwardCone)}

open scoped InnerProductSpace Matrix.Norms.Frobenius in
abbrev YangMillsV6.PoincareCoordinates := YangMillsV6.ProperLorentz × YangMillsV6.Spacetime

open scoped InnerProductSpace Matrix.Norms.Frobenius in
structure YangMillsV6.PoincareAction (H : YangMillsV6.HilbertSpace) (Labels : YangMillsV6.FieldLabels) where
  Symmetry : Type
  [one : One Symmetry]
  [mul : Mul Symmetry]
  [topology : TopologicalSpace Symmetry]
  onStates : Symmetry → H.Operator
  onLabels : Symmetry → Labels.carrier ≃ₗ[ℂ] Labels.carrier
  onTests : Symmetry → YangMillsV6.TestFunction → YangMillsV6.TestFunction
  pureTranslation : YangMillsV6.Spacetime → Symmetry
  identity : onStates 1 = ContinuousLinearMap.id ℂ _
  composition (g h : Symmetry) :
    onStates (g * h) = (onStates g).comp (onStates h)
  unitary (g : Symmetry) (state : H.carrier) :
    ‖onStates g state‖ = ‖state‖
  stronglyContinuous (state : H.carrier) :
    Continuous fun g ↦ onStates g state
  coordinates : Symmetry ≃ₜ YangMillsV6.PoincareCoordinates
  identityCoordinates : (coordinates 1).1.val = 1 ∧ (coordinates 1).2 = 0
  productCoordinates (g h : Symmetry) :
    (coordinates (g * h)).1.val = (coordinates g).1.val * (coordinates h).1.val ∧
    (coordinates (g * h)).2 = (coordinates g).1.val.val (coordinates h).2 + (coordinates g).2
  translationCoordinates (x : YangMillsV6.Spacetime) :
    (coordinates (pureTranslation x)).1.val = 1 ∧ (coordinates (pureTranslation x)).2 = x
  pullback (g : Symmetry) (f : YangMillsV6.TestFunction) (x : YangMillsV6.Spacetime) :
    onTests g f x = f (((coordinates g).1.val⁻¹).val (x - (coordinates g).2))
  translationZero : pureTranslation 0 = 1
  translationAdd (x y : YangMillsV6.Spacetime) :
    pureTranslation (x + y) = pureTranslation x * pureTranslation y

open scoped InnerProductSpace Matrix.Norms.Frobenius in
noncomputable instance YangMillsV6.PoincareAction.oneInstance {H : YangMillsV6.HilbertSpace} {L : YangMillsV6.FieldLabels} (P : YangMillsV6.PoincareAction H L) : One P.Symmetry := P.one

open scoped InnerProductSpace Matrix.Norms.Frobenius in
noncomputable instance YangMillsV6.PoincareAction.mulInstance {H : YangMillsV6.HilbertSpace} {L : YangMillsV6.FieldLabels} (P : YangMillsV6.PoincareAction H L) : Mul P.Symmetry := P.mul

open scoped InnerProductSpace Matrix.Norms.Frobenius in
noncomputable instance YangMillsV6.PoincareAction.topologyInstance {H : YangMillsV6.HilbertSpace} {L : YangMillsV6.FieldLabels} (P : YangMillsV6.PoincareAction H L) : TopologicalSpace P.Symmetry := P.topology

open scoped InnerProductSpace Matrix.Norms.Frobenius in
structure YangMillsV6.WightmanTheory (H : YangMillsV6.HilbertSpace) (Labels : YangMillsV6.FieldLabels) where
  fields : YangMillsV6.FieldSystem H Labels
  adjointLabel : Labels.carrier →ₛₗ[starRingEnd ℂ] Labels.carrier
  translations : YangMillsV6.TranslationAction H
  energyMomentum : YangMillsV6.EnergyMomentumMeasure H
  poincare : YangMillsV6.PoincareAction H Labels
  translationCompatibility (x : YangMillsV6.Spacetime) :
    poincare.onStates (poincare.pureTranslation x) = translations.operator x

open scoped InnerProductSpace Matrix.Norms.Frobenius in
structure YangMillsV6.WightmanTheory.W0
    {H : YangMillsV6.HilbertSpace} {Labels : YangMillsV6.FieldLabels} (theory : YangMillsV6.WightmanTheory H Labels) : Prop where
  spectralRepresentation : ∀ state : H.carrier, ∀ momentum : YangMillsV6.Spacetime,
    charFun (theory.energyMomentum.diagonal state) momentum =
      inner ℂ state (theory.translations.operator momentum state)
  positiveEnergy :
    theory.energyMomentum.projection YangMillsV6.forwardConeᶜ = 0
  uniqueVacuum (state : H.carrier) :
    (∀ x, theory.translations.operator x state = state) →
      ∃ scalar : ℂ, scalar • theory.fields.vacuum.1 = state

open scoped InnerProductSpace Matrix.Norms.Frobenius in
structure YangMillsV6.WightmanTheory.W1
    {H : YangMillsV6.HilbertSpace} {Labels : YangMillsV6.FieldLabels} (theory : YangMillsV6.WightmanTheory H Labels) : Prop where
  domain : theory.fields.DomainAxioms
  adjoint : theory.fields.AdjointAxiom theory.adjointLabel

open scoped InnerProductSpace Matrix.Norms.Frobenius in
structure YangMillsV6.WightmanTheory.W2
    {H : YangMillsV6.HilbertSpace} {Labels : YangMillsV6.FieldLabels} (theory : YangMillsV6.WightmanTheory H Labels) : Prop where
  labelIdentity (label : Labels.carrier) :
    theory.poincare.onLabels 1 label = label
  labelComposition (g h : theory.poincare.Symmetry)
      (label : Labels.carrier) :
    theory.poincare.onLabels (g * h) label =
      theory.poincare.onLabels g (theory.poincare.onLabels h label)
  domainInvariant (g : theory.poincare.Symmetry) :
    Set.MapsTo (theory.poincare.onStates g)
      (theory.fields.domain : Set H.carrier) theory.fields.domain
  vacuumInvariant (g : theory.poincare.Symmetry) :
    theory.poincare.onStates g theory.fields.vacuum.1 =
      theory.fields.vacuum.1
  fieldCovariance (g : theory.poincare.Symmetry)
      (label : Labels.carrier) (test : YangMillsV6.TestFunction)
      (state : theory.fields.domain) :
    theory.poincare.onStates g (theory.fields.field label test state).1 =
      (theory.fields.field (theory.poincare.onLabels g label)
        (theory.poincare.onTests g test)
        ⟨theory.poincare.onStates g state.1,
          domainInvariant g state.2⟩).1

open scoped InnerProductSpace Matrix.Norms.Frobenius in
structure YangMillsV6.WightmanTheory.W3
    {H : YangMillsV6.HilbertSpace} {Labels : YangMillsV6.FieldLabels} (theory : YangMillsV6.WightmanTheory H Labels) : Prop where
  locality : theory.fields.LocalCommutativity

open scoped InnerProductSpace Matrix.Norms.Frobenius in
structure YangMillsV6.WightmanTheory.Axioms
    {H : YangMillsV6.HilbertSpace} {Labels : YangMillsV6.FieldLabels} (theory : YangMillsV6.WightmanTheory H Labels) : Prop where
  w0 : YangMillsV6.WightmanTheory.W0 theory
  w1 : YangMillsV6.WightmanTheory.W1 theory
  w2 : YangMillsV6.WightmanTheory.W2 theory
  w3 : YangMillsV6.WightmanTheory.W3 theory

-- YangMillsTarget/WilsonLattice.lean

open scoped Distributions Matrix.Norms.Frobenius in
abbrev YangMillsV6.Points (n : ℕ) := PiLp 2 (fun _ : Fin n => YangMillsV6.Spacetime)

open scoped Distributions Matrix.Norms.Frobenius in
abbrev YangMillsV6.Site (l : ℕ+) := YangMillsV6.Axis → ZMod l.val

open scoped Distributions Matrix.Norms.Frobenius in
abbrev YangMillsV6.Configuration (g : YangMillsV6.GaugeGroup) (l : ℕ+) := (YangMillsV6.Site l × YangMillsV6.Axis) → g.image

open scoped Distributions Matrix.Norms.Frobenius in
abbrev YangMillsV6.Directions := {p : YangMillsV6.Axis × YangMillsV6.Axis // p.1 < p.2}

open scoped Distributions Matrix.Norms.Frobenius in
noncomputable instance YangMillsV6.GaugeGroup.measurableImage (g : YangMillsV6.GaugeGroup) : MeasurableSpace g.image := borel _

open scoped Distributions Matrix.Norms.Frobenius in
noncomputable instance YangMillsV6.GaugeGroup.borelImage (g : YangMillsV6.GaugeGroup) : BorelSpace g.image := ⟨rfl⟩

open scoped Distributions Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.plaquette {g : YangMillsV6.GaugeGroup} {l : ℕ+} (U : YangMillsV6.Configuration g l) (x : YangMillsV6.Site l)
    (i j : YangMillsV6.Axis) : g.image :=
  U (x,i) * (U (x + Pi.single i 1,j) *
    ((U (x + Pi.single j 1,i))⁻¹ * (U (x,j))⁻¹))

open scoped Distributions Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.wilsonEnergy {g : YangMillsV6.GaugeGroup} {l : ℕ+} (U : YangMillsV6.Configuration g l) : ℝ :=
  ∑ p : YangMillsV6.Site l × YangMillsV6.Directions,
    (1 - ((YangMillsV6.plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re / ((g.n+1 : ℕ) : ℝ))

open scoped Distributions Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.wilsonLaw (g : YangMillsV6.GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image) :
    Measure (YangMillsV6.Configuration g l) :=
  let prior : Measure (YangMillsV6.Configuration g l) := Measure.pi fun _ => haar
  let density := fun U : YangMillsV6.Configuration g l => Real.exp (-β * YangMillsV6.wilsonEnergy U)
  prior.withDensity fun U => ENNReal.ofReal (density U / ∫ V, density V ∂prior)

open scoped Distributions Matrix.Norms.Frobenius in
structure YangMillsV6.WilsonFamily (g : YangMillsV6.GaugeGroup) where
  period : ℕ → ℕ+
  denominator : ℕ → ℕ+
  periodStrict : StrictMono fun p => (period p).val
  denominatorStrict : StrictMono fun N => (denominator N).val
  beta : ℕ → ℕ → ℝ
  haar : Measure g.image
  probability : IsProbabilityMeasure haar
  invariantHaar : haar.IsHaarMeasure
  Token : Type
  insertion (N p : ℕ) : Token → YangMillsV6.Site (period p * denominator N) →
    YangMillsV6.Configuration g (period p * denominator N) → ℂ

open scoped Distributions Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.WilsonFamily.mesh
    {g : YangMillsV6.GaugeGroup} (C : YangMillsV6.WilsonFamily g) (N : ℕ) := ((C.denominator N).val : ℝ)⁻¹

open scoped Distributions Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.WilsonFamily.place
    {g : YangMillsV6.GaugeGroup} (C : YangMillsV6.WilsonFamily g) (N p : ℕ) (y : YangMillsV6.Site (C.period p * C.denominator N)) : YangMillsV6.Spacetime :=
  WithLp.toLp 2 fun i => C.mesh N * (ZMod.valMinAbs (y i) : ℝ)

open scoped Distributions Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.WilsonFamily.finiteMoment
    {g : YangMillsV6.GaugeGroup} (C : YangMillsV6.WilsonFamily g) (N p : ℕ) {n : ℕ} (labels : Fin n → C.Token)
    (x : Fin n → YangMillsV6.Site (C.period p * C.denominator N)) : ℂ :=
  ∫ U, ∏ i, C.insertion N p (labels i) (x i) U
    ∂YangMillsV6.wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar

open scoped Distributions Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.WilsonFamily.separated (n : ℕ) : Opens (YangMillsV6.Points n) :=
  ⟨{x | Function.Injective x.ofLp}, by
    classical
    have eqSet : {x : YangMillsV6.Points n | Function.Injective x.ofLp} =
        ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j), {x : YangMillsV6.Points n | x i ≠ x j} := by
      ext x
      simp only [mem_setOf_eq, mem_iInter]
      exact ⟨fun h i j hij => fun he => hij (h he), fun h i j he => by_contra fun hij => h i j hij he⟩
    rw [eqSet]
    apply isOpen_iInter_of_finite; intro i
    apply isOpen_iInter_of_finite; intro j
    apply isOpen_iInter_of_finite; intro _
    exact isOpen_ne_fun (PiLp.continuous_apply _ _ i) (PiLp.continuous_apply _ _ j)⟩

open scoped Distributions Matrix.Norms.Frobenius in
abbrev YangMillsV6.WilsonFamily.SeparatedTest (n : ℕ) := _root_.TestFunction (YangMillsV6.WilsonFamily.separated n) ℂ ⊤

open scoped Distributions Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.WilsonFamily.suitable
    {g : YangMillsV6.GaugeGroup} (C : YangMillsV6.WilsonFamily g) (p : ℕ) {n : ℕ} (t : YangMillsV6.WilsonFamily.SeparatedTest n) : Prop :=
  tsupport t ⊆ {x : YangMillsV6.Points n | ∀ i a, -((C.period p).val / (2:ℝ)) < x i a ∧
    x i a < (C.period p).val / (2:ℝ)}

open scoped Distributions Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.WilsonFamily.smear
    {g : YangMillsV6.GaugeGroup} (C : YangMillsV6.WilsonFamily g) (N p : ℕ) {n : ℕ} (v : Fin n → C.Token) (t : YangMillsV6.WilsonFamily.SeparatedTest n) : ℂ :=
  (C.mesh N : ℂ) ^ (4*n) * ∑ x : Fin n → YangMillsV6.Site (C.period p * C.denominator N),
    t (WithLp.toLp 2 fun i => C.place N p (x i)) * C.finiteMoment N p v x

open scoped Distributions Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.WilsonFamily.Converges
    {g : YangMillsV6.GaugeGroup} (C : YangMillsV6.WilsonFamily g) (volumeOrder : ℕ → ℕ)
    (unselected : {n : ℕ} → (Fin n → C.Token) → YangMillsV6.Points n → ℂ) : Prop :=
  ∀ n (v : Fin n → C.Token) (t : YangMillsV6.WilsonFamily.SeparatedTest n),
    (∀ᶠ k : ℕ in atTop, C.suitable (volumeOrder k) t) ∧ ∃ row : ℕ → ℂ,
    (∀ p, C.suitable p t → Tendsto (fun N => C.smear N p v t) atTop (𝓝 (row p))) ∧
    Tendsto (fun k => row (volumeOrder k)) atTop (𝓝 (∫ x, t x * unselected v x))

open scoped Distributions Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.WilsonFamily.ConvergesVolumeFirst
    {g : YangMillsV6.GaugeGroup} (C : YangMillsV6.WilsonFamily g)    (unselected : {n : ℕ} → (Fin n → C.Token) → YangMillsV6.Points n → ℂ) : Prop :=
  ∀ n (v : Fin n → C.Token) (t : YangMillsV6.WilsonFamily.SeparatedTest n),
    (∀ᶠ p : ℕ in atTop, C.suitable p t) ∧ ∃ col : ℕ → ℂ,
    (∀ N, Tendsto (fun p => C.smear N p v t) atTop (𝓝 (col N))) ∧
    Tendsto col atTop (𝓝 (∫ x, t x * unselected v x))

open scoped Distributions Matrix.Norms.Frobenius in
inductive YangMillsV6.LimitOrder  | torusFirst
  | volumeFirst

open scoped Distributions Matrix.Norms.Frobenius in
noncomputable def YangMillsV6.WilsonFamily.ConvergesIn
    {g : YangMillsV6.GaugeGroup} (C : YangMillsV6.WilsonFamily g) (o : YangMillsV6.LimitOrder)
    (unselected : {n : ℕ} → (Fin n → C.Token) → YangMillsV6.Points n → ℂ) : Prop :=
  match o with
  | .torusFirst => C.Converges id unselected
  | .volumeFirst => C.ConvergesVolumeFirst unselected

-- YangMillsTarget/Ingredients.lean

noncomputable def YangMillsV6.GaugeGroup.traceForm
    (g : YangMillsV6.GaugeGroup) (X Y : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) : ℝ := -(X * Y).trace.re / ((g.n + 1 : ℕ) : ℝ)

structure YangMillsV6.GaugeGroup.OrthonormalFrame (g : YangMillsV6.GaugeGroup) where
  X : Fin (Module.finrank ℝ g.lieAlgebra) → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ
  mem (a) : X a ∈ g.lieAlgebra
  spans : Submodule.span ℝ (Set.range X) = g.lieAlgebra
  orthonormal (a c) : g.traceForm (X a) (X c) = if a = c then 1 else 0

noncomputable def YangMillsV6.GaugeGroup.OrthonormalFrame.casimir {g : YangMillsV6.GaugeGroup} (F : g.OrthonormalFrame) : ℝ :=
  (∑ a, ∑ c, g.traceForm (F.X a * F.X c - F.X c * F.X a) (F.X a * F.X c - F.X c * F.X a)) /
    (Module.finrank ℝ g.lieAlgebra : ℝ)

open scoped Classical in
structure YangMillsV6.WickPolynomial (k : ℕ) where
  J : ℕ
  coeff : Fin J → ℂ
  mono : Fin J → List (Fin k)

open scoped Classical in
noncomputable def YangMillsV6.wickMonomials (k : ℕ) (W : Fin k → Fin k → YangMillsV6.Spacetime → ℂ) {n : ℕ} (mono : Fin n → List (Fin k))
    (y : Fin n → YangMillsV6.Spacetime) : ℂ :=
  let e := Fintype.equivFin (Σ i : Fin n, Fin (mono i).length)
  ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Σ i : Fin n, Fin (mono i).length))).filter
      (fun σ => (∀ s, σ (σ s) = s) ∧ ∀ s, (σ s).1 ≠ s.1),
    ∏ s ∈ (Finset.univ : Finset (Σ i : Fin n, Fin (mono i).length)).filter (fun s => e s < e (σ s)),
      W ((mono s.1).get s.2) ((mono (σ s).1).get (σ s).2) (y s.1 - y (σ s).1)

open scoped Classical in
noncomputable def YangMillsV6.TwoLoopRunning {g : YangMillsV6.GaugeGroup} (C : YangMillsV6.WilsonFamily g) : Prop :=
  ∃ F : g.OrthonormalFrame, ∃ K : ℝ, ∀ᶠ N : ℕ in atTop, ∀ p,
    let L := Real.log (C.mesh N)⁻¹
    let s := 11 * F.casimir / (24 * Real.pi ^ 2)
    |C.beta N p - s * L - 51 / 121 * s * Real.log L| ≤ K

open scoped Classical in
noncomputable def YangMillsV6.holonomy {g : YangMillsV6.GaugeGroup} {l : ℕ+} (U : YangMillsV6.Configuration g l) : YangMillsV6.Site l → List (YangMillsV6.Axis × Bool) → g.image
  | _, [] => 1
  | x, (i, true) :: rest => U (x, i) * YangMillsV6.holonomy U (x + Pi.single i 1) rest
  | x, (i, false) :: rest => (U (x - Pi.single i 1, i))⁻¹ * YangMillsV6.holonomy U (x - Pi.single i 1) rest

open scoped Classical in
noncomputable def YangMillsV6.displacement : List (YangMillsV6.Axis × Bool) → (YangMillsV6.Axis → ℤ)
  | [] => 0
  | (i, b) :: rest => (if b then Pi.single i 1 else -Pi.single i 1) + YangMillsV6.displacement rest

open scoped Classical in
structure YangMillsV6.LoopPolynomial where
  terms : ℕ
  loops : Fin terms → List (List (YangMillsV6.Axis × Bool))
  closed : ∀ t, ∀ γ ∈ loops t, YangMillsV6.displacement γ = 0

open scoped Classical in
noncomputable def YangMillsV6.LoopPolynomial.eval {g : YangMillsV6.GaugeGroup} {l : ℕ+} (P : YangMillsV6.LoopPolynomial) (coeff : Fin P.terms → ℂ)
    (U : YangMillsV6.Configuration g l) (x : YangMillsV6.Site l) : ℂ :=
  ∑ t, coeff t * ((P.loops t).map fun γ => (YangMillsV6.holonomy U x γ).val.val.trace).prod

-- YangMillsTarget/Continuation.lean

open scoped InnerProductSpace Distributions Classical NNReal in
noncomputable def YangMillsV6.timeAxisPair (r : ℝ) : YangMillsV6.Points 2 :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 (Fin.snoc (fun _ : Fin 3 => (0:ℝ))
    (Fin.append (fun _ : Fin 1 => -(r/2)) (fun _ : Fin 1 => r/2) i))

open scoped InnerProductSpace Distributions Classical NNReal in
abbrev YangMillsV6.Continuation.EuclideanPoint := EuclideanSpace ℝ (Fin 4)

open scoped InnerProductSpace Distributions Classical NNReal in
abbrev YangMillsV6.Continuation.EuclideanPoints (n : ℕ) := PiLp 2 (fun _ : Fin n => YangMillsV6.Continuation.EuclideanPoint)

open scoped InnerProductSpace Distributions Classical NNReal in
abbrev YangMillsV6.Continuation.ComplexTimes (n : ℕ) := Fin n → ℂ

open scoped InnerProductSpace Distributions Classical NNReal in
abbrev YangMillsV6.Continuation.SpacePoints (n : ℕ) := Fin n → YangMillsV6.Space

open scoped InnerProductSpace Distributions Classical NNReal in
noncomputable def YangMillsV6.Continuation.orderedTube (n : ℕ) : Set (YangMillsV6.Continuation.ComplexTimes n) :=
  {z | StrictMono fun i ↦ (z i).im}

open scoped InnerProductSpace Distributions Classical NNReal in
noncomputable def YangMillsV6.Continuation.complexShift {n : ℕ} (r : ℝ) (height : Fin n → ℝ)
    (x : YangMillsV6.Continuation.EuclideanPoints n) : YangMillsV6.Continuation.ComplexTimes n :=
  fun i ↦ (YangMillsV6.time (x.ofLp i) : ℂ) +
    ((r * height i : ℝ) : ℂ) * Complex.I

open scoped InnerProductSpace Distributions Classical NNReal in
noncomputable def YangMillsV6.Continuation.imaginaryTimes {n : ℕ} (x : YangMillsV6.Continuation.EuclideanPoints n) : YangMillsV6.Continuation.ComplexTimes n :=
  fun i ↦ (YangMillsV6.time (x.ofLp i) : ℂ) * Complex.I

open scoped InnerProductSpace Distributions Classical NNReal in
noncomputable def YangMillsV6.Continuation.spatialPoints {n : ℕ} (x : YangMillsV6.Continuation.EuclideanPoints n) : YangMillsV6.Continuation.SpacePoints n :=
  fun i ↦ YangMillsV6.spatial (x.ofLp i)

open scoped InnerProductSpace Distributions Classical NNReal in
noncomputable def YangMillsV6.Continuation.tensorTest {n : ℕ} (tests : Fin n → YangMillsV6.TestFunction)
    (x : YangMillsV6.Continuation.EuclideanPoints n) : ℂ :=
  ∏ i, tests i (x.ofLp i)

-- YangMillsTarget/Statement.lean

structure YangMillsV6.QFTCandidate where
  H : YangMillsV6.HilbertSpace
  labels : YangMillsV6.FieldLabels
  theory : YangMillsV6.WightmanTheory H labels
  schwinger {n : ℕ} : (Fin n → labels.carrier) → YangMillsV6.Points n → ℂ
  continuation {n : ℕ} : (Fin n → labels.carrier) → (Fin n → ℂ) → (Fin n → YangMillsV6.Space) → ℂ

noncomputable def YangMillsV6.QFTCandidate.schwingerAt
    (T : YangMillsV6.QFTCandidate) {n : ℕ} (a : Fin n → T.labels.carrier) (x : Fin n → YangMillsV6.Spacetime) : ℂ :=
  T.schwinger a (WithLp.toLp 2 x)

structure YangMillsV6.QFTCandidate.QFTAxioms (T : YangMillsV6.QFTCandidate) : Prop where
  wightman : T.theory.Axioms
  faithful : T.theory.fields.Faithful
  multilinear {n : ℕ} (x : YangMillsV6.Points n) (hx : x ∈ YangMillsV6.WilsonFamily.separated n) (a : Fin n → T.labels.carrier)
      (k : Fin n) : IsLinearMap ℂ (fun b : T.labels.carrier => T.schwinger (update a k b) x)
  symmetric {n : ℕ} (a : Fin n → T.labels.carrier) (x : YangMillsV6.Points n) (hx : x ∈ YangMillsV6.WilsonFamily.separated n)
      (π : Equiv.Perm (Fin n)) : T.schwinger (a ∘ π) (WithLp.toLp 2 (x.ofLp ∘ π)) = T.schwinger a x
  smooth {n : ℕ} (a : Fin n → T.labels.carrier) :
    ContDiffOn ℝ ∞ (T.schwinger a) (YangMillsV6.WilsonFamily.separated n)
  analytic {n : ℕ} (a : Fin n → T.labels.carrier) (space : Fin n → YangMillsV6.Space) :
    DifferentiableOn ℂ (fun z => T.continuation a z space) (YangMillsV6.Continuation.orderedTube n)

  continuationContinuous {n : ℕ} (a : Fin n → T.labels.carrier) :
    ContinuousOn (fun p : (Fin n → ℂ) × (Fin n → YangMillsV6.Space) => T.continuation a p.1 p.2)
      (YangMillsV6.Continuation.orderedTube n ×ˢ Set.univ)

  continuationBound {n : ℕ} (a : Fin n → T.labels.carrier) (K : Set (Fin n → ℝ)) :
    IsCompact K → (∀ h ∈ K, StrictMono h) →
    ∃ (C : ℝ) (N : ℕ), ∀ (t : Fin n → ℝ), ∀ h ∈ K, ∀ s : Fin n → YangMillsV6.Space,
      ‖T.continuation a (fun k => (t k : ℂ) + (h k : ℂ) * Complex.I) s‖ ≤ C * (1 + ‖t‖ + ‖s‖) ^ N
  root {n : ℕ} (a : Fin n → T.labels.carrier) (x : YangMillsV6.Points n) (h : StrictMono fun i => YangMillsV6.time (x i)) :
    T.continuation a (YangMillsV6.Continuation.imaginaryTimes x) (YangMillsV6.Continuation.spatialPoints x) = T.schwinger a x
  boundaryIntegrable {n : ℕ} (a : Fin n → T.labels.carrier) (height : Fin n → ℝ) (h : StrictMono height)
      (tests : Fin n → YangMillsV6.TestFunction) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    Integrable (fun x : YangMillsV6.Points n => T.continuation a (YangMillsV6.Continuation.complexShift r height x)
        (YangMillsV6.Continuation.spatialPoints x) * YangMillsV6.Continuation.tensorTest tests x)
  boundary {n : ℕ} (a : Fin n → T.labels.carrier) (height : Fin n → ℝ) (h : StrictMono height)
      (tests : Fin n → YangMillsV6.TestFunction) :
    Tendsto (fun r => ∫ x : YangMillsV6.Points n, T.continuation a (YangMillsV6.Continuation.complexShift r height x)
        (YangMillsV6.Continuation.spatialPoints x) * YangMillsV6.Continuation.tensorTest tests x) (𝓝[>] 0)
      (𝓝 (T.theory.fields.vacuumExpectation a tests))

noncomputable def YangMillsV6.QFTCandidate.WardTranslation
    (T : YangMillsV6.QFTCandidate) (Tij : YangMillsV6.Axis → YangMillsV6.Axis → T.labels.carrier) (σ : ℝ) : Prop :=
  ∀ (n : ℕ) (B : T.labels.carrier) (q : Fin n → T.labels.carrier) (x₀ : YangMillsV6.Spacetime) (xs : Fin n → YangMillsV6.Spacetime)
    (j : YangMillsV6.Axis) (χ : YangMillsV6.Spacetime → ℝ),
    Injective (Fin.cons x₀ xs : Fin (n+1) → YangMillsV6.Spacetime) → ContDiff ℝ ∞ χ → HasCompactSupport χ →
    (∀ᶠ y in 𝓝 x₀, χ y = 1) → (∀ k, ∀ᶠ y in 𝓝 (xs k), χ y = 0) →
    ∑ i, ∫ y, ((fderiv ℝ χ y (EuclideanSpace.single i 1) : ℝ) : ℂ) *
        T.schwingerAt (Fin.cons (Tij i j) (Fin.cons B q)) (Fin.cons y (Fin.cons x₀ xs))
      = (σ : ℂ) * fderiv ℝ (fun z => T.schwingerAt (Fin.cons B q) (Fin.cons z xs)) x₀ (EuclideanSpace.single j 1)

noncomputable def YangMillsV6.planeMotion (a b : YangMillsV6.Axis) (s : ℝ) (x : YangMillsV6.Spacetime) : YangMillsV6.Spacetime :=
  WithLp.toLp 2 fun c =>
    if c = a then
      (if b = YangMillsV6.timeAxis then Real.cosh s else Real.cos s) * x a +
        (if b = YangMillsV6.timeAxis then Real.sinh s else Real.sin s) * x b
    else if c = b then
      (if b = YangMillsV6.timeAxis then Real.sinh s else -Real.sin s) * x a +
        (if b = YangMillsV6.timeAxis then Real.cosh s else Real.cos s) * x b
    else x c

noncomputable def YangMillsV6.QFTCandidate.rotationFlux
    (T : YangMillsV6.QFTCandidate) (Tij : YangMillsV6.Axis → YangMillsV6.Axis → T.labels.carrier) {n : ℕ} (B : T.labels.carrier)
    (q : Fin n → T.labels.carrier) (x₀ : YangMillsV6.Spacetime) (xs : Fin n → YangMillsV6.Spacetime) (a b : YangMillsV6.Axis) (χ : YangMillsV6.Spacetime → ℝ) : ℂ :=
  ∑ i, ∫ y, ((fderiv ℝ χ y (EuclideanSpace.single i 1) : ℝ) : ℂ) *
    (((y b - x₀ b : ℝ) : ℂ) * T.schwingerAt (Fin.cons (Tij i a) (Fin.cons B q)) (Fin.cons y (Fin.cons x₀ xs)) -
      ((y a - x₀ a : ℝ) : ℂ) * T.schwingerAt (Fin.cons (Tij i b) (Fin.cons B q)) (Fin.cons y (Fin.cons x₀ xs)))

noncomputable def YangMillsV6.QFTCandidate.WardRotation
    (T : YangMillsV6.QFTCandidate) (Tij : YangMillsV6.Axis → YangMillsV6.Axis → T.labels.carrier) (σ : ℝ) : Prop :=
  ∃ κ : ℂ, (κ = Complex.I ∨ κ = -Complex.I) ∧
  ∀ (n : ℕ) (B : T.labels.carrier) (q : Fin n → T.labels.carrier) (x₀ : YangMillsV6.Spacetime) (xs : Fin n → YangMillsV6.Spacetime)
    (a b : YangMillsV6.Axis) (ρ : ℝ → T.theory.poincare.Symmetry) (χ : YangMillsV6.Spacetime → ℝ),
    a ≠ YangMillsV6.timeAxis → a ≠ b →
    (∀ s, (T.theory.poincare.coordinates (ρ s)).2 = 0 ∧
      ∀ x, (T.theory.poincare.coordinates (ρ s)).1.val.val x = YangMillsV6.planeMotion a b s x) →
    Injective (Fin.cons x₀ xs : Fin (n+1) → YangMillsV6.Spacetime) → ContDiff ℝ ∞ χ → HasCompactSupport χ →
    (∀ᶠ y in 𝓝 x₀, χ y = 1) → (∀ k, ∀ᶠ y in 𝓝 (xs k), χ y = 0) →
    HasDerivAt (fun s : ℝ => T.schwingerAt (Fin.cons (T.theory.poincare.onLabels (ρ s) B) q) (Fin.cons x₀ xs))
      ((if b = YangMillsV6.timeAxis then κ else 1) * (σ : ℂ) * T.rotationFlux Tij B q x₀ xs a b χ) 0

noncomputable def YangMillsV6.QFTCandidate.wickCorrelationOf {k : ℕ} (W : Fin k → Fin k → YangMillsV6.Spacetime → ℂ) {n : ℕ} (P : Fin n → YangMillsV6.WickPolynomial k)
    (y : Fin n → YangMillsV6.Spacetime) : ℂ :=
  ∑ j : (i : Fin n) → Fin (P i).J, (∏ i, (P i).coeff (j i)) * YangMillsV6.wickMonomials k W (fun i => (P i).mono (j i)) y

noncomputable def YangMillsV6.QFTCandidate.NotWickTheory (T : YangMillsV6.QFTCandidate) : Prop :=
  ¬ ∃ (k : ℕ) (W : Fin k → Fin k → YangMillsV6.Spacetime → ℂ) (P : T.labels.carrier → YangMillsV6.WickPolynomial k),
    ∀ (n : ℕ) (a : Fin n → T.labels.carrier) (y : Fin n → YangMillsV6.Spacetime), Injective y →
      T.schwingerAt a y = YangMillsV6.QFTCandidate.wickCorrelationOf W (fun i => P (a i)) y

noncomputable def YangMillsV6.ShortDistance.inversionAlongTime (i j : YangMillsV6.Axis) : ℝ :=
  if i = j then (if i = YangMillsV6.timeAxis then -1 else 1) else 0

noncomputable def YangMillsV6.ShortDistance.kronecker (i j : YangMillsV6.Axis) : ℝ := if i = j then 1 else 0

noncomputable def YangMillsV6.ShortDistance.ttStructure (i j k l : YangMillsV6.Axis) : ℝ :=
  (YangMillsV6.ShortDistance.inversionAlongTime i k * YangMillsV6.ShortDistance.inversionAlongTime j l
      + YangMillsV6.ShortDistance.inversionAlongTime i l * YangMillsV6.ShortDistance.inversionAlongTime j k) / 2
    - YangMillsV6.ShortDistance.kronecker i j * YangMillsV6.ShortDistance.kronecker k l / 4

noncomputable def YangMillsV6.QFTCandidate.connectedPair
    (T : YangMillsV6.QFTCandidate) (A B : T.labels.carrier) (r : ℝ) : ℂ :=
  T.schwinger ![A, B] (YangMillsV6.timeAxisPair r) -
    T.schwingerAt (fun _ : Fin 1 => A) (fun _ => 0) * T.schwingerAt (fun _ : Fin 1 => B) (fun _ => 0)

noncomputable def YangMillsV6.QFTCandidate.TraceLawNextOrder
    (T : YangMillsV6.QFTCandidate) (Θ : T.labels.carrier) (A a : ℝ) : Prop :=
  Tendsto (fun r : ℝ => (Real.log r⁻¹ / Real.log (Real.log r⁻¹)) •
      ((r ^ 8 * (Real.log r⁻¹) ^ 2 : ℝ) • T.connectedPair Θ Θ r - ((A : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 ((a * A : ℝ) : ℂ))

noncomputable def YangMillsV6.QFTCandidate.StressAndInteraction
    (T : YangMillsV6.QFTCandidate) (g : YangMillsV6.GaugeGroup) : Prop :=
  ∃ (Tij : YangMillsV6.Axis → YangMillsV6.Axis → T.labels.carrier) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ (∀ i j, Tij i j = Tij j i) ∧
    T.WardTranslation Tij σ ∧
    Tendsto (fun r : ℝ => (r ^ 8 * (Real.log r⁻¹) ^ 2 : ℝ) • T.connectedPair (∑ i, Tij i i) (∑ i, Tij i i) r) (𝓝[>] 0)
      (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 : ℝ) : ℂ)) ∧
    T.NotWickTheory ∧

    T.theory.adjointLabel (∑ i, Tij i i) = ∑ i, Tij i i ∧
    (∀ s : T.theory.poincare.Symmetry, T.theory.poincare.onLabels s (∑ i, Tij i i) = ∑ i, Tij i i) ∧

    (∀ i j k l : YangMillsV6.Axis, Tendsto (fun r : ℝ => (r ^ 8 : ℝ) • T.connectedPair (Tij i j) (Tij k l) r) (𝓝[>] 0)
      (𝓝 ((4 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 * YangMillsV6.ShortDistance.ttStructure i j k l : ℝ) : ℂ))) ∧

    T.TraceLawNextOrder (∑ i, Tij i i) (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4) (-(102 / 121)) ∧

    T.WardRotation Tij σ

noncomputable def YangMillsV6.QFTCandidate.MassGap (T : YangMillsV6.QFTCandidate) : Prop :=
  ∃ m : ℝ, 0 < m ∧ T.theory.energyMomentum.projection {q | q ≠ 0 ∧ YangMillsV6.minkowskiSquare q < m ^ 2} = 0

noncomputable def YangMillsV6.LoopPolynomial.pathRev (γ : List (YangMillsV6.Axis × Bool)) : List (YangMillsV6.Axis × Bool) := γ.reverse.map fun s => (s.1, !s.2)

noncomputable def YangMillsV6.LoopPolynomial.timeFlip (γ : List (YangMillsV6.Axis × Bool)) : List (YangMillsV6.Axis × Bool) :=
  γ.map fun s => (s.1, if s.1 = YangMillsV6.timeAxis then !s.2 else s.2)

theorem YangMillsV6.LoopPolynomial.displacement_append (γ δ : List (YangMillsV6.Axis × Bool)) :
    YangMillsV6.displacement (γ ++ δ) = YangMillsV6.displacement γ + YangMillsV6.displacement δ := by
  induction γ with
  | nil => simp [YangMillsV6.displacement]
  | cons s rest ih => obtain ⟨i, b⟩ := s; simp [YangMillsV6.displacement, ih, add_assoc]

theorem YangMillsV6.LoopPolynomial.displacement_pathRev (γ : List (YangMillsV6.Axis × Bool)) : YangMillsV6.displacement (YangMillsV6.LoopPolynomial.pathRev γ) = -YangMillsV6.displacement γ := by
  induction γ with
  | nil => simp [YangMillsV6.displacement, YangMillsV6.LoopPolynomial.pathRev]
  | cons s rest ih =>
    obtain ⟨i, b⟩ := s
    have h : YangMillsV6.LoopPolynomial.pathRev ((i, b) :: rest) = YangMillsV6.LoopPolynomial.pathRev rest ++ [(i, !b)] := by simp [YangMillsV6.LoopPolynomial.pathRev]
    rw [h, YangMillsV6.LoopPolynomial.displacement_append, ih]
    cases b <;> simp [YangMillsV6.displacement]

theorem YangMillsV6.LoopPolynomial.displacement_timeFlip (γ : List (YangMillsV6.Axis × Bool)) (a : YangMillsV6.Axis) :
    YangMillsV6.displacement (YangMillsV6.LoopPolynomial.timeFlip γ) a = if a = YangMillsV6.timeAxis then -YangMillsV6.displacement γ a else YangMillsV6.displacement γ a := by
  induction γ with
  | nil => simp [YangMillsV6.displacement, YangMillsV6.LoopPolynomial.timeFlip]
  | cons s rest ih =>
    obtain ⟨i, b⟩ := s
    have ih' : YangMillsV6.displacement (YangMillsV6.LoopPolynomial.timeFlip rest) a = if a = YangMillsV6.timeAxis then -YangMillsV6.displacement rest a else YangMillsV6.displacement rest a :=
      ih
    simp only [YangMillsV6.LoopPolynomial.timeFlip, List.map_cons] at ih' ⊢
    simp only [YangMillsV6.displacement, Pi.add_apply]
    rw [show YangMillsV6.displacement (List.map (fun s => (s.1, if s.1 = YangMillsV6.timeAxis then !s.2 else s.2)) rest) a =
      YangMillsV6.displacement (YangMillsV6.LoopPolynomial.timeFlip rest) a from rfl, ih]
    by_cases hi : i = YangMillsV6.timeAxis
    · subst hi
      by_cases ha : a = YangMillsV6.timeAxis
      · subst ha; cases b <;> simp <;> ring
      · cases b <;> simp [ha]
    · by_cases ha : a = YangMillsV6.timeAxis
      · subst ha
        cases b <;> simp [hi]
      · cases b <;> simp [hi, ha]

theorem YangMillsV6.LoopPolynomial.timeFlip_closed {γ : List (YangMillsV6.Axis × Bool)} (hγ : YangMillsV6.displacement γ = 0) : YangMillsV6.displacement (YangMillsV6.LoopPolynomial.timeFlip γ) = 0 := by
  funext a; rw [YangMillsV6.LoopPolynomial.displacement_timeFlip, hγ]; simp

noncomputable def YangMillsV6.LoopPolynomial.osConj (P : YangMillsV6.LoopPolynomial) : YangMillsV6.LoopPolynomial where
  terms := P.terms
  loops t := (P.loops t).map fun γ => YangMillsV6.LoopPolynomial.pathRev (YangMillsV6.LoopPolynomial.timeFlip γ)
  closed t γ hγ := by
    obtain ⟨δ, hδ, rfl⟩ := List.mem_map.1 hγ
    rw [YangMillsV6.LoopPolynomial.displacement_pathRev, YangMillsV6.LoopPolynomial.timeFlip_closed (P.closed t δ hδ), neg_zero]

noncomputable def YangMillsV6.WilsonFamily.ConvergesWordIn {g : YangMillsV6.GaugeGroup} (C : YangMillsV6.WilsonFamily g) (o : YangMillsV6.LimitOrder) {n : ℕ} (v : Fin n → C.Token)
    (w : YangMillsV6.Points n → ℂ) : Prop :=
  match o with
  | .torusFirst => ∀ t : YangMillsV6.WilsonFamily.SeparatedTest n,
      (∀ᶠ k : ℕ in atTop, C.suitable k t) ∧ ∃ row : ℕ → ℂ,
      (∀ p, C.suitable p t → Tendsto (fun N => C.smear N p v t) atTop (𝓝 (row p))) ∧
      Tendsto row atTop (𝓝 (∫ x, t x * w x))
  | .volumeFirst => ∀ t : YangMillsV6.WilsonFamily.SeparatedTest n,
      (∀ᶠ p : ℕ in atTop, C.suitable p t) ∧ ∃ col : ℕ → ℂ,
      (∀ N, Tendsto (fun p => C.smear N p v t) atTop (𝓝 (col N))) ∧
      Tendsto col atTop (𝓝 (∫ x, t x * w x))

structure YangMillsV6.WilsonLatticeOrigin (g : YangMillsV6.GaugeGroup) (T : YangMillsV6.QFTCandidate) where
  denominator : ℕ → ℕ+
  denominatorStrict : StrictMono fun N => (denominator N).val
  ratio : ∃ B : ℕ, ∀ N, (denominator (N + 1)).val ≤ B * (denominator N).val
  beta : ℕ → ℕ → ℝ
  betaVolume : ∃ βinf : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p, P ≤ p → ∀ N, |beta N p - βinf N| ≤ ε
  haar : Measure g.image
  probability : IsProbabilityMeasure haar
  invariantHaar : haar.IsHaarMeasure
  Index : Type
  field : Index → T.labels.carrier
  loops : Index → YangMillsV6.LoopPolynomial
  coeff : (N p : ℕ) → (i : Index) → Fin (loops i).terms → ℂ

noncomputable def YangMillsV6.WilsonLatticeOrigin.wilson
    {g : YangMillsV6.GaugeGroup} (den : ℕ → ℕ+) (hden : StrictMono fun N => (den N).val) (beta : ℕ → ℕ → ℝ)
    (haar : Measure g.image) (hp : IsProbabilityMeasure haar) (hh : haar.IsHaarMeasure)
    (Tok : Type) (P : Tok → YangMillsV6.LoopPolynomial) (coeff : (N p : ℕ) → (t : Tok) → Fin (P t).terms → ℂ) :
    YangMillsV6.WilsonFamily g where
  period p := ⟨p + 1, Nat.succ_pos p⟩
  denominator := den
  periodStrict := by
    intro a b h
    show a + 1 < b + 1
    omega
  denominatorStrict := hden
  beta := beta
  haar := haar
  probability := hp
  invariantHaar := hh
  Token := Tok
  insertion N p t x U := (P t).eval (coeff N p t) U x

noncomputable def YangMillsV6.WilsonLatticeOrigin.family
    {g : YangMillsV6.GaugeGroup} {T : YangMillsV6.QFTCandidate} (R : YangMillsV6.WilsonLatticeOrigin g T) : YangMillsV6.WilsonFamily g :=
  YangMillsV6.WilsonLatticeOrigin.wilson R.denominator R.denominatorStrict R.beta R.haar R.probability R.invariantHaar R.Index R.loops R.coeff

noncomputable def YangMillsV6.WilsonLatticeOrigin.single
    {g : YangMillsV6.GaugeGroup} {T : YangMillsV6.QFTCandidate} (R : YangMillsV6.WilsonLatticeOrigin g T) (P : YangMillsV6.LoopPolynomial) (c : (N : ℕ) → Fin P.terms → ℂ) : YangMillsV6.WilsonFamily g :=
  YangMillsV6.WilsonLatticeOrigin.wilson R.denominator R.denominatorStrict R.beta R.haar R.probability R.invariantHaar Unit (fun _ => P)
    (fun N _ _ => c N)

noncomputable def YangMillsV6.WilsonLatticeOrigin.singleVol
    {g : YangMillsV6.GaugeGroup} {T : YangMillsV6.QFTCandidate} (R : YangMillsV6.WilsonLatticeOrigin g T) (P : YangMillsV6.LoopPolynomial) (c : (N p : ℕ) → Fin P.terms → ℂ) : YangMillsV6.WilsonFamily g :=
  YangMillsV6.WilsonLatticeOrigin.wilson R.denominator R.denominatorStrict R.beta R.haar R.probability R.invariantHaar Unit (fun _ => P)
    (fun N p _ => c N p)

noncomputable def YangMillsV6.WilsonLatticeOrigin.extendedVol
    {g : YangMillsV6.GaugeGroup} {T : YangMillsV6.QFTCandidate} (R : YangMillsV6.WilsonLatticeOrigin g T) (P : YangMillsV6.LoopPolynomial) (c : (N p : ℕ) → Fin P.terms → ℂ) : YangMillsV6.WilsonFamily g :=
  YangMillsV6.WilsonLatticeOrigin.wilson R.denominator R.denominatorStrict R.beta R.haar R.probability R.invariantHaar (Option R.Index)
    (fun o => o.elim P R.loops)
    (fun N p o => match o with
      | none => c N p
      | some i => R.coeff N p i)

noncomputable def YangMillsV6.WilsonLatticeOrigin.osPair
    {g : YangMillsV6.GaugeGroup} {T : YangMillsV6.QFTCandidate} (R : YangMillsV6.WilsonLatticeOrigin g T) (P : YangMillsV6.LoopPolynomial) (c : (N : ℕ) → Fin P.terms → ℂ) : YangMillsV6.WilsonFamily g :=
  YangMillsV6.WilsonLatticeOrigin.wilson R.denominator R.denominatorStrict R.beta R.haar R.probability R.invariantHaar Bool
    (fun b => bif b then P else P.osConj)
    (fun N _ b => match b with
      | true => c N
      | false => fun k => starRingEnd ℂ (c N k))

structure YangMillsV6.WilsonLatticeOrigin.ValidIn
    {g : YangMillsV6.GaugeGroup} {T : YangMillsV6.QFTCandidate} (R : YangMillsV6.WilsonLatticeOrigin g T) (o : YangMillsV6.LimitOrder) : Prop where
  spans : Submodule.span ℂ (Set.range R.field) = ⊤
  twoLoop : YangMillsV6.TwoLoopRunning R.family
  converges : R.family.ConvergesIn o (fun v => T.schwinger (R.field ∘ v))
  closed : ∀ (P : YangMillsV6.LoopPolynomial) (c : (N : ℕ) → Fin P.terms → ℂ) (U : {n : ℕ} → (Fin n → Unit) → YangMillsV6.Points n → ℂ),
    (R.single P c).ConvergesIn o U →
    (∃ w : YangMillsV6.Points 2 → ℂ, (R.osPair P c).ConvergesWordIn o ![false, true] w) →
    ∃ (ℓ : T.labels.carrier) (c' : (N p : ℕ) → Fin P.terms → ℂ),
      (R.singleVol P c').ConvergesIn o U ∧
      (R.extendedVol P c').ConvergesIn o (fun v => T.schwinger (fun k => (v k).elim ℓ R.field))

noncomputable def YangMillsV6.WilsonLatticeOrigin.Valid
    {g : YangMillsV6.GaugeGroup} {T : YangMillsV6.QFTCandidate} (R : YangMillsV6.WilsonLatticeOrigin g T) : Prop := ∃ o : YangMillsV6.LimitOrder, R.ValidIn o

noncomputable def YangMillsV6.GaugeGroup.TraceSeesAutomorphisms (g' : YangMillsV6.GaugeGroup) : Prop :=
  ∀ φ : g'.image ≃ₜ* g'.image, (∀ u : g'.image, (φ u).1.1.trace = u.1.1.trace) →
    ∃ h : g'.image, ∀ u : g'.image, φ u = h * u * h⁻¹

structure YangMillsV6.IsYangMills (g : YangMillsV6.GaugeGroup) (T : YangMillsV6.QFTCandidate) : Prop where
  qft : T.QFTAxioms
  lattice : ∃ g' : YangMillsV6.GaugeGroup, Nonempty (g.image ≃ₜ* g'.image) ∧ g'.TraceSeesAutomorphisms ∧
    ∃ R : YangMillsV6.WilsonLatticeOrigin g' T, R.Valid
  physics : T.StressAndInteraction g

noncomputable def YangMillsV6.MillenniumYangMills : Prop :=
  ∀ g : YangMillsV6.GaugeGroup, g.IsSimple → ConnectedSpace g.image → ∃ T : YangMillsV6.QFTCandidate, YangMillsV6.IsYangMills g T ∧ T.MassGap

def wishpool_target_prop : Prop := YangMillsV6.MillenniumYangMills
