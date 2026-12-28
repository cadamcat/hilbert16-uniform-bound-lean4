import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Availability
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Ordinary
import Hilbert16.OrdinaryPacketPackages.Affine.Plans
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Responses
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Affine.Sources
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.OrdinaryPacketPackages.Pending.AffineFlagCoherence
/-!
# Coherence, subspaces and later growth under an affine ordinary change

A pair of new families is carried back to the old core. At a real point of
both tests' ordinary domains the reference paths are analytic, so equal real
jets of the new references give equal real jets of the old ones, which are
fixed real combinations of them. Old representatives of the pulled functions
are the same representatives, and local identity of germs is carried along the
continuous affine change of inputs.

A real affine ordinary subspace through the new germ point is the image of the
subspace through the old germ point cut out by the transformed equations.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} (b c : Space n)
  (L : Space n ≃L[ℝ] Space n)

/-! ### Real jets of carried tests -/

theorem realJet_push_reference {W : PacketRequest m n k b}
    (T : PacketTest F n c (pullRequest b c L W)) {u : ℝ} (hu : (u : ℂ) ∈ T.ordinary.domain)
    (j : Fin n) {a : ℕ} (ha : 0 < a) :
    realJet a (fun v => ((pushPacketTest b c L T).ordinary.real_reference v j : ℂ)) u =
      ∑ i, ((L.symm.symm.toContinuousLinearMap (Pi.single i 1) j : ℝ) : ℂ) *
        realJet a (fun v => (T.ordinary.real_reference v i : ℂ)) u :=
  realJet_affine_image (testRealDomain_open T.ordinary) hu (testReference_smooth T.ordinary)
    (b - L.symm.symm c) L.symm.symm.toContinuousLinearMap j ha

/-- Finite-jet equivalence of new tests at a real point of both ordinary
domains gives finite-jet equivalence of the carried tests. -/
theorem testsJetEquivalent_push {W W' : PacketRequest m n k b}
    {T : PacketTest F n c (pullRequest b c L W)} {U : PacketTest F n c (pullRequest b c L W')}
    {r : ℕ} {z : ℂ} (hT : (z.re : ℂ) ∈ T.ordinary.domain) (hU : (z.re : ℂ) ∈ U.ordinary.domain)
    (h : TestsJetEquivalent r T U z) :
    TestsJetEquivalent r (pushPacketTest b c L T) (pushPacketTest b c L U) z := by
  obtain ⟨hfree, hval, hjet⟩ := h
  refine ⟨hfree, ?_, ?_⟩
  · change complexAffineOrdinary b c L.symm.symm (T.ordinary.value z) =
      complexAffineOrdinary b c L.symm.symm (U.ordinary.value z)
    rw [hval]
  · intro a ha j
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · have href : T.ordinary.real_reference z.re = U.ordinary.real_reference z.re := by
        funext i
        exact Complex.ofReal_injective (hjet 0 ha i)
      change (((pushPacketTest b c L T).ordinary.real_reference z.re j : ℝ) : ℂ) =
        (((pushPacketTest b c L U).ordinary.real_reference z.re j : ℝ) : ℂ)
      change ((affineOrdinaryMap b c L.symm.symm (T.ordinary.real_reference z.re) j : ℝ) : ℂ) =
        ((affineOrdinaryMap b c L.symm.symm (U.ordinary.real_reference z.re) j : ℝ) : ℂ)
      rw [href]
    · rw [realJet_push_reference b c L T hT j hpos, realJet_push_reference b c L U hU j hpos]
      exact Finset.sum_congr rfl fun i _ => by rw [hjet a ha i]

/-! ### Atoms and representatives -/

variable {C : PacketCore Tag F n b}

theorem oldAtom_function (a : PacketAtom (affineCore b c L C)) :
    a.function = affinePull b c L (oldAtom b c L a).function := by
  cases a <;> rfl

theorem oldAtom_push_lift {W : PacketRequest m n k b} {T : PacketTest F n c (pullRequest b c L W)}
    (E : PacketEvaluation (affineCore b c L C) T) (a : PacketAtom (affineCore b c L C)) :
    ((oldAtom b c L a).evaluation (pushEvaluation b c L E)).lift = (a.evaluation E).lift := by
  cases a <;> rfl

theorem oldAtom_push_domain {W : PacketRequest m n k b}
    {T : PacketTest F n c (pullRequest b c L W)}
    (E : PacketEvaluation (affineCore b c L C) T) (a : PacketAtom (affineCore b c L C)) :
    (oldAtom b c L a).domain (pushEvaluation b c L E) = a.domain E := by
  cases a <;> rfl

/-- A representative of a pulled function is a representative of the old
function at the image point. -/
def oldRepresentativeAt {f : LiftedFunction Tag (n + k)} {lift : Tag} {x y : ComplexSpace (n + k)}
    (r : RepresentativeAt (affinePull b c L f) lift x) (hy : complexAffinePacketInput k b c L x = y) :
    RepresentativeAt f lift y where
  representative := r.representative
  contains := hy ▸ r.contains
  same_lift := r.same_lift

theorem continuous_complexAffinePacketInput :
    Continuous (complexAffinePacketInput k b c L) :=
  (complexAffinePacketInput_smooth b c L).continuous

/-- A representative of a pulled atom function along a new test is a
representative of the old atom function along the carried test. -/
def oldAtomRepresentative {W : PacketRequest m n k b} {T : PacketTest F n c (pullRequest b c L W)}
    (E : PacketEvaluation (affineCore b c L C) T) (a : PacketAtom (affineCore b c L C))
    {x y : ComplexSpace (n + k)} (r : RepresentativeAt a.function (a.evaluation E).lift x)
    (hy : complexAffinePacketInput k b c L x = y) :
    RepresentativeAt (oldAtom b c L a).function
      ((oldAtom b c L a).evaluation (pushEvaluation b c L E)).lift y := by
  cases a <;> exact oldRepresentativeAt b c L r hy

theorem germ_of_oldAtomRepresentative {W W' : PacketRequest m n k b}
    {T : PacketTest F n c (pullRequest b c L W)} {T' : PacketTest F n c (pullRequest b c L W')}
    (E : PacketEvaluation (affineCore b c L C) T) (E' : PacketEvaluation (affineCore b c L C) T')
    (a : PacketAtom (affineCore b c L C)) {x x' y y' : ComplexSpace (n + k)}
    (hy : complexAffinePacketInput k b c L x = y) (hy' : complexAffinePacketInput k b c L x' = y')
    (r : RepresentativeAt a.function (a.evaluation E).lift x)
    (r' : RepresentativeAt a.function (a.evaluation E').lift x')
    (h : (oldAtom b c L a).function.value (oldAtomRepresentative b c L E a r hy).representative
      =ᶠ[𝓝 y] (oldAtom b c L a).function.value
        (oldAtomRepresentative b c L E' a r' hy').representative) :
    a.function.value r.representative =ᶠ[𝓝 x] a.function.value r'.representative := by
  subst hy hy'
  cases a <;> exact h.comp_tendsto ((continuous_complexAffinePacketInput b c L).tendsto x)

/-! ### Coherence -/

/-- Coherence of the transported core with the carried plans: two new families
are carried back to the old core, where the old coherence identifies the old
germs at the carried inputs. -/
def pullCoherence {order : ℕ} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (H : PacketCoherence C order plan) :
    PacketCoherence (affineCore b c L C) order (pullPlans b c L plan) where
  identifies R R' ι ι' A A' E E' hA hA' := by
    obtain ⟨H₀, H₀', hH, hH', hid⟩ := H.identifies (pushRequest b c L R) (pushRequest b c L R')
      ι ι' (pushControlled b c L A) (pushControlled b c L A')
      (fun i => pushEvaluation b c L (E i)) (fun i => pushEvaluation b c L (E' i)) hA hA'
    refine ⟨H₀, H₀', hH, hH', ?_⟩
    intro i i' z a ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
    have hx := pushPacketTest_input b c L (A.test i) z
    have hx' := pushPacketTest_input b c L (A'.test i') z
    have hold := hid i i' z (oldAtom b c L a) ho ho' hre hre'
      (testsJetEquivalent_push b c L hre hre' hjet)
      ((congrArg C.primitiveLift (oldAtom_push_lift b c L (E i) a)).trans
        (hlift.trans (congrArg C.primitiveLift (oldAtom_push_lift b c L (E' i') a)).symm))
      ((congrArg (z ∈ ·) (oldAtom_push_domain b c L (E i) a)).mpr hz)
      ((congrArg (z ∈ ·) (oldAtom_push_domain b c L (E' i') a)).mpr hz') hr hr'
      (oldAtomRepresentative b c L (E i) a r hx) (oldAtomRepresentative b c L (E' i') a r' hx')
    exact germ_of_oldAtomRepresentative b c L (E i) (E' i') a hx hx' r r' hold
  identifies_flag := pullCoherence_identifies_flag b c L H

/-! ### Ordinary subspaces -/

/-- The equations of the old subspace whose image is the new subspace. -/
def oldConstraint {p : ℕ} (M : Fin p → Fin n → ℝ) : Fin p → Fin n → ℝ :=
  fun e j => ∑ i, M e i * L.symm (Pi.single j 1) i

theorem constraint_sum_affine {p : ℕ} (M : Fin p → Fin n → ℝ) (v : ComplexSpace n) (e : Fin p) :
    ∑ i, (M e i : ℂ) * (complexAffineOrdinary c b L.symm v i - (c i : ℂ)) =
      ∑ j, (oldConstraint L M e j : ℂ) * (v j - (b j : ℂ)) := by
  have hb : ∀ i, (((L.symm b) i : ℝ) : ℂ) =
      ∑ j, ((L.symm (Pi.single j 1) i : ℝ) : ℂ) * (b j : ℂ) := by
    intro i
    rw [show L.symm b i = L.symm.toContinuousLinearMap b i from rfl, clm_apply_eq_sum]
    push_cast
    rfl
  have hin : ∀ i, complexAffineOrdinary c b L.symm v i - (c i : ℂ) =
      ∑ j, ((L.symm (Pi.single j 1) i : ℝ) : ℂ) * (v j - (b j : ℂ)) := by
    intro i
    simp only [mul_sub, Finset.sum_sub_distrib, ← hb i]
    simp only [complexAffineOrdinary, Pi.add_apply, complexOrdinaryLinear_apply, Pi.sub_apply,
      Complex.ofReal_sub, ContinuousLinearEquiv.coe_coe]
    ring
  simp only [hin, Finset.mul_sum, oldConstraint, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

theorem constraint_affine_iff {p : ℕ} (M : Fin p → Fin n → ℝ) (v : ComplexSpace n) :
    OrdinaryConstraint c M (complexAffineOrdinary c b L.symm v) ↔
      OrdinaryConstraint b (oldConstraint L M) v := by
  unfold OrdinaryConstraint
  simp only [constraint_sum_affine]

theorem target_constraint {p : ℕ} (M : Fin p → Fin n → ℝ) (t : Space n)
    (h : OrdinaryConstraint c M (fun j => (t j : ℂ))) :
    OrdinaryConstraint b (oldConstraint L M) (fun j => (affineOrdinaryMap b c L t j : ℂ)) := by
  rw [← complexAffineOrdinary_real, ← constraint_affine_iff, complexAffineOrdinary_left_inv]
  exact h

/-! ### Later growth -/

theorem push_refines_joinRequest (R : PacketRequest m n k b) (R' : PacketRequest m n k c) :
    (pushRequest b c L R').Refines (joinRequest b c L R R') :=
  ⟨fun _ h => h, fun _ h => h, Finset.subset_union_right, fun _ h => h, le_rfl, fun _ => le_rfl,
    fun _ h => h, fun _ h => h, le_rfl, le_rfl, le_rfl, fun _ h => h, fun _ h => h, fun _ h => h⟩

/-- A growth extension of a later new request pushes to a growth extension of
the old request realizing it. -/
theorem push_growthExtension_join {Lr R' : PacketRequest m n k c} (R : PacketRequest m n k b)
    (h : Lr.GrowthExtension R') :
    (pushRequest b c L Lr).GrowthExtension (joinRequest b c L R R') where
  refines := refines_trans (pushRequest_refines h.refines) (push_refines_joinRequest b c L R R')
  retainedJoins := h.retainedJoins
  derivatives := (pushWords_mono L h.derivatives).trans Finset.subset_union_right
  maximumJoinEpsilon := h.maximumJoinEpsilon
  normalizations := h.normalizations
  jetOrder := h.jetOrder
  taylorOrder := h.taylorOrder
  backstep := h.backstep
  angularBufferPowers := h.angularBufferPowers
  safeIntervalLength := h.safeIntervalLength
  collarWindowConstant := h.collarWindowConstant

end Hilbert16.OrdinaryPacketPackages
