import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.RetargetedResponseGrowth
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputFamily
/-! # Coverage on a retained request on the same input paths -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Hilbert16.Blueprint Hilbert16.LocalElimination

/-- Request retargeting leaves the full raw evaluations on the retained
regions. Their original common threshold covers the weaker demand.
Source: `03-separation.tex:91–147`, `04-calculus.tex:34–39,46–77,95–109`. -/
theorem PacketFamilyCoverage.retainedInput
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R S : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b S ι} {Ev : ∀ i, PacketEvaluation C (A.test i)}
    {B : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (B.test i)}
    (refines : R.Refines S)
    (tests : B.test = fun i => retainedInputTest (A.test i) refines)
    (threshold : B.threshold = A.threshold)
    (evaluation : ∀ i, E i = ((congrFun tests i).symm ▸ retainedInputEvaluation (Ev i) refines))
    (covered : PacketFamilyCoverage A Ev) : PacketFamilyCoverage B E := by
  obtain ⟨H, shapes, cover⟩ := covered
  refine ⟨H, by simpa only [threshold] using shapes, ?_⟩
  intro i z ready
  have move {t : PacketTest F n b R} (test : retainedInputTest (A.test i) refines = t)
      (w : t.InWindow H z.re) :
      let ev := (test ▸ retainedInputEvaluation (Ev i) refines : PacketEvaluation C t)
      t.CoverAt ev.domain ev.backgroundRawDomain z := by
    cases test
    have oldWindow : (A.test i).InWindow H z.re :=
      ⟨(sub_le_sub_left refines.2.2.2.2.2.2.2.2.2.2.1 _).trans w.1, w.2⟩
    exact (cover i z oldWindow).weaken refines
  rw [evaluation i]
  exact move (congrFun tests i).symm ready

#print axioms PacketFamilyCoverage.retainedInput

end Hilbert16.Blueprint
