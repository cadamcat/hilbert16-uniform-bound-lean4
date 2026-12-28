import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawCarriedStates
import Hilbert16.RequestRooms.AngularRooms
/-! # Ordinary tests whose real reference is read on the whole real axis

The real reference of an ordinary test is fixed by its values on the ordinary domain only. Read it as the real part
of the values on the whole axis. The tests, their controls and all their real jets on the domain are unchanged, and
an ordinary coordinate or an affine constraint which holds for all values holds for the reference as well.
Source: `03-separation.tex:78–112`; `04-calculus.tex:46–77,223–241,695–713`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type} {N : ℕ}

private theorem realJet_congr {f g : ℝ → ℂ} {u : ℝ} (near : f =ᶠ[𝓝 u] g) (a : ℕ) : realJet a f u = realJet a g u := by
  have all : realJet a f =ᶠ[𝓝 u] realJet a g := by
    induction a with
    | zero => exact near
    | succ a ih =>
      have step (h : ℝ → ℂ) : realJet (a + 1) h = deriv (realJet a h) := Function.iterate_succ_apply' _ a h
      rw [step, step]
      exact ih.deriv
  exact all.eq_of_nhds

private theorem realTaylor_congr {f g : ℝ → ℂ} {u : ℝ} (near : f =ᶠ[𝓝 u] g) (q : ℕ) :
    realTaylor q f u = realTaylor q g u := by
  funext v
  exact Finset.sum_congr rfl fun h _ => by rw [realJet_congr near h]

private theorem reference_near (O : OrdinaryTest n b N) {u : ℝ} (here : (u : ℂ) ∈ O.domain) (j : Fin n) :
    (fun w : ℝ => (((O.value w j).re : ℝ) : ℂ)) =ᶠ[𝓝 u] fun w => (O.real_reference w j : ℂ) := by
  filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (O.domain_open.mem_nhds here)] with w hw
  rw [O.real_agreement w hw, Complex.ofReal_re]

/-- The same ordinary test, with its real reference read on the whole real axis.
Source: `04-calculus.tex:46–77,695–713`. -/
def ordinaryOnRealAxis (O : OrdinaryTest n b N) : OrdinaryTest n b N :=
  { O with
    real_reference := fun u j => (O.value u j).re
    real_agreement := fun u here => by
      funext j
      rw [O.real_agreement u here, Complex.ofReal_re]
    slow_jets := fun j a positive bound => (O.slow_jets j a positive bound).congr' (by
      filter_upwards [eventually_gt_atTop O.start] with u hu
      exact (realJet_congr (reference_near O (O.forward_domain u (by simpa using hu)
        (by simpa using O.halfWidth_positive)) j) a).symm) }

theorem ordinaryOnRealAxis_reference (O : OrdinaryTest n b N) {u : ℝ} (here : (u : ℂ) ∈ O.domain) :
    (ordinaryOnRealAxis O).real_reference u = O.real_reference u := by
  funext j
  exact Complex.ofReal_injective (reference_near O here j).eq_of_nhds

theorem ordinaryOnRealAxis_jet (O : OrdinaryTest n b N) {u : ℝ} (here : (u : ℂ) ∈ O.domain) (j : Fin n) (a : ℕ) :
    realJet a (fun w => ((ordinaryOnRealAxis O).real_reference w j : ℂ)) u =
      realJet a (fun w => (O.real_reference w j : ℂ)) u :=
  realJet_congr (reference_near O here j) a

/-- An ordinary coordinate which vanishes identically vanishes in the reference. -/
theorem ordinaryOnRealAxis_zero (O : OrdinaryTest n b N) {j : Fin n} (zero : ∀ z, O.value z j = 0) (u : ℝ) :
    (ordinaryOnRealAxis O).real_reference u j = 0 := by
  change (O.value u j).re = 0
  rw [zero, Complex.zero_re]

/-- A real affine constraint of all values holds for the reference. -/
theorem ordinaryOnRealAxis_affine (O : OrdinaryTest n b N) {d : ℕ} {M : Fin d → Fin n → ℝ}
    (affine : ∀ z, OrdinaryConstraint b M (O.value z)) (u : ℝ) :
    OrdinaryConstraint b M (fun j => ((ordinaryOnRealAxis O).real_reference u j : ℂ)) := by
  intro e
  have real := congrArg Complex.re (affine u e)
  rw [Complex.re_sum, Complex.zero_re] at real
  have each (i : Fin n) : ((M e i : ℂ) * (O.value u i - (b i : ℂ))).re = M e i * ((O.value u i).re - b i) := by
    rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]
  rw [Finset.sum_congr rfl fun i _ => each i] at real
  change ∑ i, (M e i : ℂ) * ((((O.value u i).re : ℝ) : ℂ) - (b i : ℂ)) = 0
  exact_mod_cast real

/-- The same packet test with its reference read on the real axis. -/
def testOnRealAxis (T : PacketTest F n b R) : PacketTest F n b R :=
  { T with ordinary := ordinaryOnRealAxis T.ordinary }

/-- The same controlled family with the references read on the real axis.
Source: `04-calculus.tex:46–77,695–713,745–786`. -/
def testsOnRealAxis (A : ControlledPacketTests F b R ι) : ControlledPacketTests F b R ι := by
  have foot (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (inside : z ∈ ((A.test i).geometry.room sign j).domain) :
      (z.re : ℂ) ∈ (A.test i).ordinary.domain := by
    have past := (A.test i).cut_lt_re_of_mem_room inside
    exact A.ordinary_forward_strip i z.re (by rw [(A.test i).geometry_backstep]; simpa using past)
      (by simpa using past.le) (by simpa using (A.test i).ordinary.halfWidth_positive)
  exact { A with
    test := fun i => testOnRealAxis (A.test i)
    ordinary_jet_bound := fun i j a ha u hu late => by
      have h := A.ordinary_jet_bound i j a ha u hu late
      rwa [← ordinaryOnRealAxis_jet (A.test i).ordinary hu j a] at h
    positive_jet_small := fun L i j a ha hb u hu late near => by
      have h := A.positive_jet_small L i j a ha hb u hu late near
      rwa [← ordinaryOnRealAxis_jet (A.test i).ordinary hu j a] at h
    individual_return := fun W opened inside i => by
      obtain ⟨start, returned⟩ := A.individual_return W opened inside i
      refine ⟨max start ((A.test i).ordinary.start + 1), fun u hu => ?_⟩
      have here : (u : ℂ) ∈ (A.test i).ordinary.domain := (A.test i).ordinary.forward_domain u
        (by rw [Complex.ofReal_re]; linarith [(le_max_right start _).trans hu])
        (by simpa using (A.test i).ordinary.halfWidth_positive)
      change (ordinaryOnRealAxis (A.test i).ordinary).real_reference u ∈ W
      rw [ordinaryOnRealAxis_reference _ here]
      exact returned u ((le_max_left _ _).trans hu)
    ordinary_room_drift := by
      obtain ⟨K, drift⟩ := A.ordinary_room_drift
      refine ⟨K, fun i sign j z inside late small => ?_⟩
      have h := drift i sign j z inside late small
      change ‖(A.test i).ordinary.value z -
        fun l => ((ordinaryOnRealAxis (A.test i).ordinary).real_reference z.re l : ℂ)‖ ≤ _
      rwa [ordinaryOnRealAxis_reference _ (foot i sign j z inside)]
    ordinary_derivative_taylor := by
      obtain ⟨K, nonnegative, control⟩ := A.ordinary_derivative_taylor
      refine ⟨K, nonnegative, fun i sign band j u v inside => ?_⟩
      obtain ⟨jets, errors⟩ := control i sign band j u v inside
      have here : (u : ℂ) ∈ (A.test i).ordinary.domain := by
        have h := foot i sign band _ inside
        simpa using h
      refine ⟨fun p low high => ?_, fun q p high low upto => ?_⟩
      · have h := jets p low high
        rwa [← ordinaryOnRealAxis_jet (A.test i).ordinary here j p] at h
      · have h := errors q p high low upto
        rwa [← realTaylor_congr (reference_near (A.test i).ordinary here j) q] at h }

theorem testsOnRealAxis_angular {A : ControlledPacketTests F b R ι} (angular : A.InAngularRooms) :
    (testsOnRealAxis A).InAngularRooms :=
  angular.elim fun p h => ⟨p, h.1, h.2⟩

/-- The Taylor controls hold with the references read on the real axis. -/
theorem testsOnRealAxis_taylor {A : ControlledPacketTests F b R ι} {M : ℕ} (T : OrdinaryTaylorControl A M) :
    Nonempty (OrdinaryTaylorControl (testsOnRealAxis A) M) := by
  refine ⟨{
    constant := T.constant
    constant_positive := T.constant_positive
    smallJets := T.smallJets
    real_jet_bound := fun i j a ha u hu late => ?_
    positive_jet_small := fun L i j a positive ha u hu late near => ?_
    comparison := fun i sign band j u v inside late => ?_ }⟩
  · have h := T.real_jet_bound i j a ha u hu late
    rwa [← ordinaryOnRealAxis_jet (A.test i).ordinary hu j a] at h
  · have h := T.positive_jet_small L i j a positive ha u hu late near
    rwa [← ordinaryOnRealAxis_jet (A.test i).ordinary hu j a] at h
  · have past := (A.test i).cut_lt_re_of_mem_room inside
    have here : (u : ℂ) ∈ (A.test i).ordinary.domain := by
      refine A.ordinary_forward_strip i u (by rw [(A.test i).geometry_backstep]; simpa using past)
        (by simpa using past.le) (by simpa using (A.test i).ordinary.halfWidth_positive)
    have h := T.comparison i sign band j u v inside late
    rwa [← realTaylor_congr (reference_near (A.test i).ordinary here j) M] at h

/-- The family with the references read on the real axis is carried with the original one.
Source: `02-flags.tex:659–697`; `04-calculus.tex:46–77,663–713`. -/
theorem testsOnRealAxis_carried {room : Set (Space (n + k))} {background : Space (n + k) → Space m} {sidePower : ℝ}
    {A : ControlledPacketTests F b R ι} (h : CarriedFamily room background sidePower A) :
    CarriedFamily room background sidePower (testsOnRealAxis A) :=
  h.on_paths id (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (fun _ => le_rfl) h.side_power
    (h.taylor.elim testsOnRealAxis_taylor)

#print axioms ordinaryOnRealAxis_zero
#print axioms ordinaryOnRealAxis_affine
#print axioms testsOnRealAxis
#print axioms testsOnRealAxis_angular
#print axioms testsOnRealAxis_carried

end Hilbert16.CleanRoom.JointGrowth
