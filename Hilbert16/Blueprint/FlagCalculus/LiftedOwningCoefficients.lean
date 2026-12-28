import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AmbientAtomGerms
import Hilbert16.Blueprint.FlagCalculus.AmbientOwningCoefficients
import Hilbert16.Blueprint.FlagCalculus.AmbientUnits.AmbientOuterTaylorUnit
import Hilbert16.Blueprint.FlagCalculus.AmbientUnits.ContDiffOnOwningPolynomial
import Hilbert16.Blueprint.FlagCalculus.CanonicalCoefficientGerms
import Hilbert16.Blueprint.FlagCalculus.CoefficientAtomSupport
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.GraphCoordinates
import Hilbert16.Blueprint.FlagCalculus.ImplicitFactory
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOuterTaylorSystem
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOwningCoefficientField
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.OwningTruncations
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.Retest.ImplicitCorrection
import Hilbert16.Retest.ImplicitFiber
import Hilbert16.Retest.ImplicitReplay
import Hilbert16.Retest.PrefixSupport
/-!
# Lifted actual implicit coefficient functions

All sufficiently deep actual finite rooms represent a single smooth
lifted coefficient. The independent unknown state is retained, and
agreement on overlaps follows from the original raw determinations.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- One solved comparison room representing the coefficient at the requested
exponent. Its original raw truncation covers that exponent, while its
unknown state remains an independent ambient input.
Source: 04-calculus.tex:1033–1048,1089–1105. -/
structure OwningCoefficientRoom (P : OrdinaryImplicitProblem Tag F n q b root)
    (sign : Bool) (band : Fin m) (a : ℝ) where
  budget : ℝ
  adequate : a ≤ budget
  selected : FiniteOwningTruncations P sign band budget
  field : FiniteOwningCoefficientField P sign band
  selected_terms : field.terms = selected.terms
  taylor : FiniteOuterTaylorSystem field
  unit : AmbientOuterTaylorUnit taylor

namespace OwningCoefficientRoom

variable {sign : Bool} {band : Fin m} {a : ℝ}

/-- Every representative uses the full original seed support below the
requested coefficient; no atom agreement is supplied separately. -/
theorem seeds_full (R : OwningCoefficientRoom P sign band a)
    (g : Retest.FlagExponent 1) (hg : g ≤ owningExponent a) :
    g ∈ (finiteOwningSeeds R.field.terms R.field.positive).support ↔
      g ∈ (fullOwningSeeds P sign band).support := by
  have hab : owningExponent a ≤ owningExponent R.budget := by
    change toLex (a, PUnit.unit) ≤ toLex (R.budget, PUnit.unit)
    exact Prod.Lex.toLex_mono ⟨R.adequate, le_rfl⟩
  have h := R.selected.full_seeds_congr_below g (hg.trans hab)
  simpa only [FiniteOwningTruncations.seeds, R.selected_terms] using h

/-- The actual coefficient functions agree on every genuine common
room with the same retained primitive determination. -/
theorem overlap (R T : OwningCoefficientRoom P sign band a)
    (lift : R.field.lift = T.field.lift) (i : Fin q) :
    Set.EqOn (fun z => R.unit.ambient.coefficient a z i)
      (fun z => T.unit.ambient.coefficient a z i)
      (R.field.outer.tube ∩ T.field.outer.tube) := by
  intro z hz
  exact R.unit.ambient.coefficient_overlap T.unit.ambient lift
    (fun g hg => (R.seeds_full g hg).trans (T.seeds_full g hg).symm)
    a le_rfl i z hz

end OwningCoefficientRoom

section Independent

variable {s : Bool} {j : Fin m} {a : ℝ}

/-- The degree-one zero-child tensor as a matrix acting on the unknown.
Source: `04-calculus.tex:1018–1026`. -/
def owningLinearTerm (A : OwningTaylorAtom q → ℂ) (v : ComplexSpace q) : ComplexSpace q :=
  fun i => ∑ color : Fin 1 → Fin q, A (.tensor 0 1 color i) * ∏ t, v (color t)

/-- The inverse entries act in the same coordinates.
Source: `04-calculus.tex:1037–1047`. -/
def owningInverseTerm (A : OwningTaylorAtom q → ℂ) (v : ComplexSpace q) : ComplexSpace q :=
  fun i => ∑ l, A (.inverse i l) * v l

/-- On one open set take the actual zero child and all positive children
below the requested exponent. Their ordinary derivatives determine the
Taylor tensors. The inverse entries invert the actual linear term.
Source: `04-calculus.tex:95–109,1018–1048,1080–1087`. -/
structure OwningCoefficientWindow (P : OrdinaryImplicitProblem Tag F n q b root)
    (s : Bool) (j : Fin m) (a : ℝ) where
  /-- The retained determination of all entries. Source: `04-calculus.tex:95–100,223–241`. -/
  lift : Tag
  /-- The common independent input set. Source: `04-calculus.tex:95–109,1018–1048`. -/
  room : Set (ComplexSpace (n + k) × ComplexSpace q)
  /-- Use local representatives on an open set. Source: `04-calculus.tex:95–100`. -/
  opened : IsOpen room
  /-- The old child functions before substitution. Source: `04-calculus.tex:1006–1029`. -/
  child : ℝ → (ComplexSpace (n + k) × ComplexSpace q) → ComplexSpace q
  /-- Keep the actual zero child and each original positive seed up to the requested exponent. Source: `04-calculus.tex:1018–1048`. -/
  actual : ∀ v, (v = 0 ∨ v ∈ fullOwningSeedValues P s j ∧ v ≤ a) →
    ∀ z ∈ room, ∀ i, ∃ r : RepresentativeAt ((P.equation i).raw s (PacketLabel.child j 0 v))
      lift (ordinaryGraphInput z.1 z.2), child v z i = r.value
  /-- The tensor coordinates and inverse entries. Source: `04-calculus.tex:1018–1048`. -/
  atom : OwningTaylorAtom q → (ComplexSpace (n + k) × ComplexSpace q) → ℂ
  /-- These are the independent derivatives with their Taylor factorials. Only the ordinary constant is omitted. Source: `04-calculus.tex:1010–1027`. -/
  tensor : ∀ v h color i z, z ∈ room →
    atom (.tensor v h color i) z = if v = 0 ∧ h = 0 then 0 else
      (1 / (h.factorial : ℂ)) * unknownWirtingerJet (List.ofFn color)
        (fun u => child v (z.1, u) i) z.2
  /-- Both inverse identities are pointwise at the independent input. Source: `04-calculus.tex:1037–1047`. -/
  inverse : ∀ z ∈ room,
    Function.LeftInverse (owningInverseTerm (fun t => atom t z)) (owningLinearTerm (fun t => atom t z)) ∧
    Function.RightInverse (owningInverseTerm (fun t => atom t z)) (owningLinearTerm (fun t => atom t z))
  /-- Retain the differentiated finite factors on the room. Source: `04-calculus.tex:95–109,1080–1087`. -/
  smooth : ∀ t, ContDiffOn ℝ (⊤ : ℕ∞) (atom t) room

namespace OwningCoefficientWindow

variable (R T : OwningCoefficientWindow P s j a)

/-- Actual tensor entries agree on a common determination before solving
any equation, even when the underlying finite lists differ.
Source: `04-calculus.tex:95–109,223–241,1018–1048`. -/
theorem tensor_eq (hl : R.lift = T.lift) (v : ℝ)
    (hv : v = 0 ∨ v ∈ fullOwningSeedValues P s j ∧ v ≤ a)
    (h : ℕ) (color : Fin h → Fin q) (i : Fin q)
    (z : ComplexSpace (n + k) × ComplexSpace q) (hz : z ∈ R.room ∩ T.room) :
    R.atom (.tensor v h color i) z = T.atom (.tensor v h color i) z := by
  have opened : IsOpen {u : ComplexSpace q | (z.1, u) ∈ R.room ∩ T.room} :=
    (R.opened.inter T.opened).preimage (continuous_const.prodMk continuous_id)
  have heq : (fun u => R.child v (z.1, u) i) =ᶠ[nhds z.2] fun u => T.child v (z.1, u) i := by
    filter_upwards [opened.mem_nhds hz] with u hu
    obtain ⟨r, hr⟩ := R.actual v hv _ hu.1 i
    obtain ⟨t, ht⟩ := T.actual v hv _ hu.2 i
    exact hr.trans ((((P.equation i).raw s (PacketLabel.child j 0 v)).overlap
      r.representative t.representative (r.same_lift.trans (hl.trans t.same_lift.symm))
      ⟨r.contains, t.contains⟩).trans ht.symm)
  rw [R.tensor _ _ _ _ _ hz.1, T.tensor _ _ _ _ _ hz.2,
    (unknownWirtingerJet_eventuallyEq heq (List.ofFn color)).self_of_nhds]

/-- Matrix inversion is unique at each independent point of the overlap.
Source: `04-calculus.tex:1037–1047`. -/
theorem inverse_eq (hl : R.lift = T.lift) (i l : Fin q)
    (z : ComplexSpace (n + k) × ComplexSpace q) (hz : z ∈ R.room ∩ T.room) :
    R.atom (.inverse i l) z = T.atom (.inverse i l) z := by
  have eq : owningLinearTerm (fun t => R.atom t z) = owningLinearTerm (fun t => T.atom t z) := by
    funext v r
    unfold owningLinearTerm
    exact Finset.sum_congr rfl fun c _ => congrArg (· * _) (R.tensor_eq T hl 0 (.inl rfl) 1 c r z hz)
  have inv : owningInverseTerm (fun t => R.atom t z) = owningInverseTerm (fun t => T.atom t z) := by
    funext v
    apply (R.inverse z hz.1).1.injective
    rw [(R.inverse z hz.1).2 v, eq, (T.inverse z hz.2).2 v]
  have entry := congrFun (congrFun inv (Pi.single l 1)) i
  simpa [owningInverseTerm, Pi.single_apply] using entry

/-- Evaluate exactly the finite polynomial of the original full seed set.
Source: `04-calculus.tex:1037–1048,1091–1105`. -/
def value (i : Fin q) (z : ComplexSpace (n + k) × ComplexSpace q) :=
  MvPolynomial.eval (fun t => R.atom t z)
    (owningCoefficientPolynomial (fullOwningSeeds P s j) (owningExponent a) i)

/-- The finite formula is intrinsic on overlaps of its old determinations.
Source: `04-calculus.tex:95–109,223–241,1037–1048`. -/
theorem value_eq (hl : R.lift = T.lift) (i : Fin q) :
    EqOn (R.value i) (T.value i) (R.room ∩ T.room) := by
  intro z hz
  let poly := owningCoefficientPolynomial (fullOwningSeeds P s j) (owningExponent a) i
  have atoms (t) (ht : t ∈ poly.vars) : R.atom t z = T.atom t z := by
    have allowed := owningCoefficientPolynomial_allowed (fullOwningSeeds P s j)
      (owningExponent a) i t ht
    cases t with
    | inverse l k => exact R.inverse_eq T hl l k z hz
    | tensor v h color row =>
      refine R.tensor_eq T hl v ?_ h color row z hz
      rcases allowed with ⟨hv, le⟩
      rcases Set.mem_insert_iff.mp hv with e | pos
      · exact Or.inl (congrArg Prod.fst (congrArg ofLex e))
      exact Or.inr ⟨(fullOwningSeeds_mem P s j (owningExponent v)).mp pos,
        Prod.Lex.monotone_fst (owningExponent v) (owningExponent a) le⟩
  change MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun atom => R.atom atom z) poly =
    MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun atom => T.atom atom z) poly
  exact MvPolynomial.eval₂Hom_congr' rfl (fun t ht _ => atoms t ht) rfl

end OwningCoefficientWindow

/-- A solved comparison tube gives such a window, using precisely its
actual old representatives and its inverse linear part.
Source: `04-calculus.tex:839–855,889–925,1018–1048`. -/
def OwningCoefficientRoom.toWindow (R : OwningCoefficientRoom P s j a) : OwningCoefficientWindow P s j a where
  lift := R.field.lift
  room := R.field.outer.tube
  opened := R.field.outer.tube_open
  child := R.field.coefficient
  actual := by
    intro v hv z hz i
    apply R.field.actual v _ z.1 z.2 hz i
    rcases hv with rfl | ⟨⟨positive, l, child⟩, le⟩
    · exact Finset.mem_insert_self _ _
    rw [R.selected_terms]
    exact Finset.mem_insert_of_mem
      (R.selected.retains_below_budget l child positive (le.trans R.adequate))
  atom := R.unit.ambient.atomValue
  tensor := by intros; rfl
  inverse := by
    intro z hz
    let A := R.unit.ambient
    let lift (v : ComplexSpace q) : Fin q → (ComplexSpace (n + k) × ComplexSpace q) → ℂ :=
      fun i _ => v i
    have act (w : Fin q → (ComplexSpace (n + k) × ComplexSpace q) → ℂ) :
        owningLinearTerm (fun t => A.atomValue t z) (fun i => w i z) =
          fun i => A.equation.jacobian w i z := by
      funext i
      exact (A.jacobian_value w z hz i).symm
    have inv (w : Fin q → (ComplexSpace (n + k) × ComplexSpace q) → ℂ) :
        owningInverseTerm (fun t => A.atomValue t z) (fun i => w i z) =
          fun i => A.equation.jacobian.symm w i z := by
      funext i
      exact (A.inverse_apply w z i).symm
    constructor
    · intro v
      exact (congrArg (owningInverseTerm (fun t => A.atomValue t z)) (act (lift v))).trans
        ((inv _).trans (by rw [LinearEquiv.symm_apply_apply]))
    · intro v
      exact (congrArg (owningLinearTerm (fun t => A.atomValue t z)) (inv (lift v))).trans
        ((act _).trans (by rw [LinearEquiv.apply_symm_apply]))
  smooth := R.unit.smooth

/-- On solved inputs the regular formula is the original coefficient.
Source: `04-calculus.tex:1006–1048`. -/
theorem OwningCoefficientRoom.toWindow_value (R : OwningCoefficientRoom P s j a) (i : Fin q)
    (z : ComplexSpace (n + k) × ComplexSpace q) (hz : z ∈ R.field.outer.tube) :
    (OwningCoefficientRoom.toWindow R).value i z = R.unit.ambient.coefficient a z i := by
  have seeds : finiteOwningSeeds R.field.terms R.field.positive = R.selected.seeds := by
    simp [FiniteOwningTruncations.seeds, R.selected_terms]
  have eq := R.unit.ambient.coefficient_polynomial a i z hz
  have le : owningExponent a ≤ owningExponent R.budget := by
    change toLex (a, PUnit.unit) ≤ toLex (R.budget, PUnit.unit)
    exact Prod.Lex.toLex_mono ⟨R.adequate, le_rfl⟩
  rw [seeds, R.selected.coefficient_polynomial_full (owningExponent a) le i] at eq
  exact eq.symm

/-- The finite polynomial is zero off the strictly positive seed
semigroup. This is independent of every Jacobian and coefficient value.
Source: `04-calculus.tex:1032–1048,1091–1105`. -/
theorem owningCoefficientPolynomial_zero (S : PositiveImplicitSeeds 1) (g : Retest.FlagExponent 1)
    (out : g ∉ implicitPositiveClosure S) (i : Fin q) :
    owningCoefficientPolynomial S g i = 0 := by
  classical
  have empty : (finite_positiveImplicitFiber (implicitSeedGeometry S) g).toFinset = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    rw [Set.Finite.mem_toFinset, positiveImplicitFiber_eq,
      Retest.implicitCoefficientFiber_eq_empty_of_not_mem S.positive out] at ht
    exact ht
  unfold owningCoefficientPolynomial
  cases Retest.implicitReplayDepth S.prefixLeftFinite S.positive g with
  | zero => rfl
  | succ d =>
    rw [owningPolynomialReplay]
    simp only [owningPolynomialStep, empty, Finset.sum_empty]

/-- The independent polynomial vanishes outside the positive closure.
Source: `04-calculus.tex:1032–1048,1091–1105`. -/
theorem OwningCoefficientWindow.value_zero (R : OwningCoefficientWindow P s j a)
    (out : owningExponent a ∉ implicitPositiveClosure (fullOwningSeeds P s j))
    (i : Fin q) (z : ComplexSpace (n + k) × ComplexSpace q) : R.value i z = 0 := by
  simp only [OwningCoefficientWindow.value, owningCoefficientPolynomial_zero _ _ out, map_zero]

end Independent

/-- The coefficient function on independent regular windows.
Source: `04-calculus.tex:95–109,1018–1048,1068–1087`. -/
def liftedOwningCoefficient (P : OrdinaryImplicitProblem Tag F n q b root)
    (sign : Bool) (band : Fin m) (a : ℝ) (i : Fin q) : LiftedFunction Tag ((n + q) + k) where
  Representative := OwningCoefficientWindow P sign band a
  tag := OwningCoefficientWindow.lift
  domain := fun R => (ordinaryGraphEquiv n k q).symm ⁻¹' R.room
  domain_open := fun R => R.opened.preimage (ordinaryGraphEquiv n k q).symm.continuous
  value := fun R z => R.value i (ordinaryGraphPair z)
  smooth := fun R => (contDiffOn_owningPolynomial R.room R.atom R.smooth
    (owningCoefficientPolynomial (fullOwningSeeds P sign band) (owningExponent a) i)).comp_continuousLinearMap
      ((ordinaryGraphEquiv n k q).symm.toContinuousLinearMap.restrictScalars ℝ)
  overlap := fun R T hl _ hz => R.value_eq T hl i hz

/-- Evaluate the finite polynomial before graph substitution.
Source: `04-calculus.tex:1018–1048,1068–1087`. -/
theorem liftedOwningCoefficient_value {sign : Bool} {band : Fin m} {a : ℝ}
    (R : OwningCoefficientWindow P sign band a) (i : Fin q)
    (y : ComplexSpace (n + k)) (x : ComplexSpace q) :
    (liftedOwningCoefficient P sign band a i).value R (ordinaryGraphInput y x) =
      R.value i (y, x) := by
  change R.value i (ordinaryGraphPair (ordinaryGraphInput y x)) = _
  rw [ordinaryGraphPair_input]

/-- Membership in the original open window is unchanged by the graph
coordinate permutation. Source: `04-calculus.tex:95–109,1018–1048`. -/
theorem liftedOwningCoefficient_room {sign : Bool} {band : Fin m} {a : ℝ}
    (R : OwningCoefficientWindow P sign band a) (i : Fin q)
    (y : ComplexSpace (n + k)) (x : ComplexSpace q) :
    ordinaryGraphInput y x ∈ (liftedOwningCoefficient P sign band a i).domain R ↔
      (y, x) ∈ R.room := by
  change ordinaryGraphPair (ordinaryGraphInput y x) ∈ R.room ↔ _
  rw [ordinaryGraphPair_input]

#print axioms OwningCoefficientRoom.seeds_full
#print axioms OwningCoefficientRoom.overlap
#print axioms liftedOwningCoefficient
#print axioms liftedOwningCoefficient_value
#print axioms liftedOwningCoefficient_room

end Hilbert16.Blueprint
