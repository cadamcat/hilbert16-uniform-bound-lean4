import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestLastExpArithmetic
/-! # Comparison of flag germs without raw demands

Coherence of a core at every plan contains a plan without transitions, raw labels and comparison names. So it compares
the flag germs of arbitrary controlled families, at the orders of their own requests.
Source: 04-calculus.tex:95–109,223–241,662–673,927–939. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- The comparison tests keep their original numerical controls and
ordinary box. No raw occurrence or transition is newly requested from
such a test: it compares only its locally represented germs.
Source: 04-calculus.tex:95–109,223–241,662–673,927–939. -/
def comparisonOnlyRequest (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with labels := ∅, domainUses := [], transitions := [], normalizations := ∅ }

/-- The arbitrary-plan coherence clause may use an identity plan when
there are no transition cuts, with no additional comparison names. -/
def comparisonOnlyPlan (C : PacketCore Tag F n b) (R : PacketRequest m n k b) : PlannedPacketRequest C R :=
  if h : R.transitions = [] then
    { working := R
      refines := R.refines_refl
      comparisons := []
      comparisons_clockFree := fun _ held => (List.not_mem_nil held).elim
      buffer_requests := fun _ held => held
      safe_interval := le_rfl
      collar_window := le_rfl
      truncation := fun _ held => (List.not_mem_nil (h ▸ held)).elim
      truncation_terms := fun _ held => (List.not_mem_nil (h ▸ held)).elim
      child_use := fun _ held => (List.not_mem_nil (h ▸ held)).elim
      backgroundTruncation := fun _ _ _ _ held => (List.not_mem_nil (h ▸ held)).elim
      backgroundTruncation_terms := fun _ _ _ _ held => (List.not_mem_nil (h ▸ held)).elim
      background_child_use := fun _ _ _ _ held => (List.not_mem_nil (h ▸ held)).elim }
  else (buildInitialSourcePlan C R).toPlannedPacketRequest

theorem comparisonOnlyPlan_working (C : PacketCore Tag F n b) (R : PacketRequest m n k b) :
    (comparisonOnlyPlan C (comparisonOnlyRequest R)).working = comparisonOnlyRequest R := by
  unfold comparisonOnlyPlan
  have empty : (comparisonOnlyRequest R).transitions = [] := rfl
  rw [dite_eq_left empty]

theorem comparisonOnlyPlan_names (C : PacketCore Tag F n b) (R : PacketRequest m n k b) :
    (comparisonOnlyPlan C (comparisonOnlyRequest R)).comparisons = [] := by
  unfold comparisonOnlyPlan
  have empty : (comparisonOnlyRequest R).transitions = [] := rfl
  rw [dite_eq_left empty]

/-- Read the same tests and flag atoms on the comparison-only request.
The ordinary values, real jets and entire band geometry are identical. -/
def comparisonOnlyTests (A : ControlledPacketTests F b R ι) :
    ControlledPacketTests F b (comparisonOnlyRequest R) ι :=
  { A with test := fun i => { A.test i with } }

def comparisonOnlyFlags {T : PacketTest F n b R} (E : PacketFlagAtomEvaluation C T) :
    PacketFlagAtomEvaluation C ({ T with } : PacketTest F n b (comparisonOnlyRequest R)) :=
  { E with }

section Core

open Filter
open scoped Topology

variable {Q W U : PacketRequest m n k b} {κ : Type}

set_option maxHeartbeats 3000000

private theorem flagCoherenceOnWorkingRequests (plan : ∀ R, PlannedPacketRequest C R) (order : ℕ)
    (coherence : PacketFlagCoherence C order plan) (sameR : (plan R).working = W) (sameQ : (plan Q).working = U)
    (A : ControlledPacketTests F b W ι) (B : ControlledPacketTests F b U κ)
    (E : ∀ i, PacketFlagAtomEvaluation C (A.test i)) (G : ∀ i, PacketFlagAtomEvaluation C (B.test i))
    (covers : A.Covers (plan R).comparisons) (names : B.Covers (plan Q).comparisons) :
    ∃ H K : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ e ∈ K.comparisons, ∃ t ∈ B.threshold.comparisons, e.1 = t.1) ∧
      ∀ i l z (a : PacketFlagAtom C), order ≤ W.jetOrder → order ≤ U.jetOrder →
        (z.re : ℂ) ∈ (A.test i).ordinary.domain → (z.re : ℂ) ∈ (B.test l).ordinary.domain →
        TestsJetEquivalent order (A.test i) (B.test l) z →
        C.primitiveLift (a.evaluation (E i)).lift = C.primitiveLift (a.evaluation (G l)).lift →
        z ∈ a.domain (E i) → z ∈ a.domain (G l) →
        H.Ready (A.test i).path z.re → K.Ready (B.test l).path z.re →
        ∀ (r : RepresentativeAt a.function (a.evaluation (E i)).lift ((A.test i).input z))
          (t : RepresentativeAt a.function (a.evaluation (G l)).lift ((B.test l).input z)),
          a.function.value r.representative =ᶠ[𝓝 ((A.test i).input z)] a.function.value t.representative := by
  subst W
  subst U
  exact coherence R Q ι κ A B E G covers names

/-- Coherence at all plans reads the exact inherited flag germs on
unchanged original comparison tests, without asking for any new raw
label or transition cut. -/
theorem coreFlagGerms_of_coherence_onAllPlans (order : ℕ)
    (coherence : ∀ plan : ∀ R, PlannedPacketRequest C R, PacketCoherence C order plan)
    (tests : ControlledPacketTests F b W ι) (later : ControlledPacketTests F b U κ)
    (E : ∀ i, PacketFlagAtomEvaluation C (tests.test i))
    (G : ∀ l, PacketFlagAtomEvaluation C (later.test l)) :
    ∃ H K : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ tests.threshold.comparisons, e.1 = t.1) ∧
      (∀ e ∈ K.comparisons, ∃ t ∈ later.threshold.comparisons, e.1 = t.1) ∧
      ∀ i l z (a : PacketFlagAtom C), order ≤ W.jetOrder → order ≤ U.jetOrder →
        (z.re : ℂ) ∈ (tests.test i).ordinary.domain → (z.re : ℂ) ∈ (later.test l).ordinary.domain →
        TestsJetEquivalent order (tests.test i) (later.test l) z →
        C.primitiveLift (a.evaluation (E i)).lift = C.primitiveLift (a.evaluation (G l)).lift →
        z ∈ a.domain (E i) → z ∈ a.domain (G l) →
        H.Ready (tests.test i).path z.re → K.Ready (later.test l).path z.re →
        ∀ (r : RepresentativeAt a.function (a.evaluation (E i)).lift ((tests.test i).input z))
          (t : RepresentativeAt a.function (a.evaluation (G l)).lift ((later.test l).input z)),
          a.function.value r.representative =ᶠ[𝓝 ((tests.test i).input z)] a.function.value t.representative := by
  let plan := comparisonOnlyPlan C
  let A := comparisonOnlyTests tests
  let B := comparisonOnlyTests later
  let E₀ : ∀ i, PacketFlagAtomEvaluation C (A.test i) := fun i => comparisonOnlyFlags (E i)
  let G₀ : ∀ i, PacketFlagAtomEvaluation C (B.test i) := fun i => comparisonOnlyFlags (G i)
  have covers : A.Covers (plan (comparisonOnlyRequest W)).comparisons := by
    change A.Covers (comparisonOnlyPlan C (comparisonOnlyRequest W)).comparisons
    rw [comparisonOnlyPlan_names]
    exact fun _ held => (List.not_mem_nil held).elim
  have names : B.Covers (plan (comparisonOnlyRequest U)).comparisons := by
    change B.Covers (comparisonOnlyPlan C (comparisonOnlyRequest U)).comparisons
    rw [comparisonOnlyPlan_names]
    exact fun _ held => (List.not_mem_nil held).elim
  obtain ⟨H, K, left, right, identify⟩ := flagCoherenceOnWorkingRequests plan order (coherence plan).identifies_flag
    (comparisonOnlyPlan_working C W) (comparisonOnlyPlan_working C U) A B E₀ G₀ covers names
  refine ⟨H, K, left, right, ?_⟩
  intro i l z a orderA orderB realA realB jets primitive here there readyA readyB r t
  have sameLiftA : (a.evaluation (E₀ i)).lift = (a.evaluation (E i)).lift := by cases a <;> rfl
  have sameLiftB : (a.evaluation (G₀ l)).lift = (a.evaluation (G l)).lift := by cases a <;> rfl
  have sameDomainA : a.domain (E₀ i) = a.domain (E i) := by cases a <;> rfl
  have sameDomainB : a.domain (G₀ l) = a.domain (G l) := by cases a <;> rfl
  have primitive₀ : C.primitiveLift (a.evaluation (E₀ i)).lift = C.primitiveLift (a.evaluation (G₀ l)).lift := by
    rw [sameLiftA, sameLiftB]
    exact primitive
  let first : RepresentativeAt a.function (a.evaluation (E₀ i)).lift ((A.test i).input z) :=
    ⟨r.representative, r.contains, r.same_lift.trans sameLiftA.symm⟩
  let second : RepresentativeAt a.function (a.evaluation (G₀ l)).lift ((B.test l).input z) :=
    ⟨t.representative, t.contains, t.same_lift.trans sameLiftB.symm⟩
  exact identify i l z a orderA orderB realA realB jets primitive₀ (sameDomainA.symm ▸ here)
    (sameDomainB.symm ▸ there) readyA readyB first second

end Core

#print axioms comparisonOnlyPlan_working
#print axioms comparisonOnlyPlan_names
#print axioms coreFlagGerms_of_coherence_onAllPlans

end Hilbert16.CleanRoom.JointGrowth
