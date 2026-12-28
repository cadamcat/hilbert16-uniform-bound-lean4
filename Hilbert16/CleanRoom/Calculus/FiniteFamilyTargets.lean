import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ReadyAngularGrowth
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Separation.ForwardDomains
/-! # Numerical forward thresholds for finite test families -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι}

/-- Every fixed threshold in a controlled family's comparisons is
eventually satisfied on all members of a finite subfamily at once.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem finiteFamily_eventually_ready [Finite ι] (A : ControlledPacketTests F b R ι)
    {H : RateThreshold m}
    (names : ∀ e ∈ H.comparisons, ∃ d ∈ A.threshold.comparisons, e.1 = d.1) :
    ∀ᶠ u in atTop, ∀ i, H.Ready (A.test i).path u := by
  have each (i : ι) : ∀ᶠ u in atTop, H.Ready (A.test i).path u :=
    (eventually_all_finite H.comparisons.finite_toSet).mpr fun e he => by
      obtain ⟨d, hd, same⟩ := names e he
      rw [same]
      exact (A.comparisons_diverge i d hd).eventually_ge_atTop e.2
  exact ((eventually_all_finite (finite_univ : (univ : Set ι).Finite)).mpr
    (fun i _ => each i)).mono fun _ ready i => ready i (mem_univ i)

/-- The smallest logarithm imposes a common real-time floor, including at the
start of a member's ray. If a family has one eventual time for a threshold,
a numerical rate comparison therefore pays it at the original targets.
Source: 02-flags.tex:288–295; 04-calculus.tex:46–77. -/
theorem forwardThreshold_of_eventually_ready (A : ControlledPacketTests F b R ι)
    {H : RateThreshold m} (ready : ∀ᶠ u in atTop, ∀ i, H.Ready (A.test i).path u) :
    ∃ tail, CommonFar A tail ∧ ∀ i u, (A.test i).path.start ≤ u →
      tail.Ready (A.test i).path u → H.Ready (A.test i).path u := by
  obtain ⟨U, after⟩ := eventually_atTop.mp ready
  let tail : RateThreshold m := ⟨(List.finRange m).map fun j => (.logarithm j, Real.exp U)⟩
  refine ⟨tail, ?_, ?_⟩
  · intro e he
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    exact Or.inl ⟨j, rfl⟩
  · intro i u afterStart target
    let P := (A.test i).path
    have time : Real.exp U ≤ P.referenceLog P.smallestNode u :=
      target (.logarithm P.smallestNode, Real.exp U)
        (List.mem_map.mpr ⟨P.smallestNode, List.mem_finRange _, rfl⟩)
    rw [Hilbert16.Separation.smallest_log_of_start_le P afterStart] at time
    exact after u (Real.exp_le_exp.mp time) i

/-- On a finite family the actual response's own comparison list and its
bound threshold can both be paid by a numerical real-time floor.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,110–122. -/
theorem FlagPacketResponse.at_finite_family_targets [Finite ι]
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} (O : FlagPacketResponse A seed) :
    ∃ far, CommonFar A far ∧ ResponseAtTargets O far := by
  let H : RateThreshold m := ⟨O.threshold.comparisons ++ O.bounds.threshold.comparisons⟩
  have names : ∀ e ∈ H.comparisons, ∃ d ∈ A.threshold.comparisons, e.1 = d.1 := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact O.threshold_expressions e h
    · obtain ⟨d, hd, eq⟩ := O.bounds.threshold_expressions e h
      obtain ⟨c, hc, same⟩ := O.family_threshold_expressions d hd
      exact ⟨c, hc, eq.trans same⟩
  obtain ⟨far, numerical, ready⟩ := forwardThreshold_of_eventually_ready A
    (finiteFamily_eventually_ready A names)
  refine ⟨far, numerical, ?_⟩
  intro i z target
  obtain ⟨ray, bounds⟩ := (RateThreshold.ready_append O.threshold O.bounds.threshold).mp
    (ready i z.re ((A.test i).path_backstep.trans target.1) target.2.2)
  refine ⟨fun past sign j => ?_, (PacketTest.SameInputs.ready_iff (O.same_inputs i) O.bounds.threshold z.re).mpr bounds⟩
  have starts := (O.full_forward_ray i z.re past ray sign).1
  simpa only [(O.family.test i).geometry.common_start, Complex.ofReal_re] using starts

#print axioms finiteFamily_eventually_ready
#print axioms forwardThreshold_of_eventually_ready
#print axioms FlagPacketResponse.at_finite_family_targets

end Hilbert16.CleanRoom
