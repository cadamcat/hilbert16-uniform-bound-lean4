import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BackgroundRealJet
import Hilbert16.CleanRoom.RealInputs
import Hilbert16.EliminationCharts.PacketRestrictionComposition
/-! # First-band jet bounds at the selected real anchors

Use all independent words of one order in a single finite request.
The family supplying the actual lifts also supplies the uniform
jet constant and its own rate thresholds.
Source: `03-separation.tex:91–112`, `04-calculus.tex:46–77,95–109,
141–158,197–205,704–794`, `05-elimination.tex:120–131`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Background

open Set Filter Hilbert16.Blueprint Hilbert16.EliminationCharts
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T : PacketTargets C R} {rates : List (RateExpression m)}

theorem anchor_ready (I : IndependentAnchorTests T rates)
    (bounds : UniformPacketBounds I.family I.evaluation) :
    ∀ᶠ q in atTop, bounds.threshold.Ready (I.family.test q).path
      (I.family.test q).workingAnchor := by
  refine (eventually_all_finite bounds.threshold.comparisons.finite_toSet).mpr fun e he => ?_
  obtain ⟨t,ht,eq⟩ := bounds.threshold_expressions e he
  rw [eq]
  exact (I.anchors_far t ht).eventually_ge_atTop e.2

theorem real_below {s : Bool} (room : BandRoom s) {t : ℝ} (mem : (t : ℂ) ∈ room.domain) :
    (t : ℂ) ∈ room.belowSide := by
  refine ⟨mem,?_⟩
  have far : room.start < t := mem.1
  have good := (room.collar_small t far).1
  have side := (room.ordered t far).2.1
  simp only [signedHeight,Complex.ofReal_im,Complex.ofReal_re,mul_zero]
  linarith [room.collar_positive t far,room.side_positive t far]

theorem sampled_jet (I : IndependentAnchorTests T rates) (q : ℕ)
    (order : ℕ) {K : ℝ} (pos : 0 ≤ K) (i : Fin m)
    (jets : ∀ color : Fin order → ComplexDerivativeSlot (n+k),
      ‖((I.evaluation q).background true C.firstBand i).jet (List.ofFn color)
        (I.family.test q).workingAnchor‖ ≤ K) :
    ‖iteratedFDeriv ℝ order (fun y => C.realBackgroundFunction y i)
      (T.point (I.subsequence q))‖ ≤ (2 * ((n+k : ℕ) : ℝ)) ^ order * K := by
  let x := T.point (I.subsequence q)
  let t := I.family.test q
  let E := I.evaluation q
  let g := C.background true C.firstBand i
  have first : C.firstBand = T.firstBand := Fin.ext (C.firstBand_zero.trans T.firstBand_zero.symm)
  have room : (t.workingAnchor : ℂ) ∈ (t.geometry.room true C.firstBand).domain := by
    rw [first]
    exact I.anchor_room q true
  have input : t.input t.workingAnchor = complexify (n+k) x := I.anchor_input q
  obtain ⟨r,eq⟩ := (E.background true C.firstBand i).sample_representative room
  have tag : g.tag r.representative = C.realLift x := by
    refine r.same_lift.trans ((E.background_lift _ _ _).trans ?_)
    rw [first]
    exact (I.anchor_lift q true).trans (T.lift_real _)
  have mem : complexify (n+k) x ∈ g.domain r.representative := input ▸ r.contains
  let u : RepresentativeAt g (C.realLift x) (complexify (n+k) x) :=
    ⟨r.representative,mem,tag⟩
  have er := actual_germ (T.point_admissible (I.subsequence q)) i u
  rw [(er.iteratedFDeriv ℝ order).eq_of_nhds]
  refine real_restriction _ (g.domain_open _) (g.smooth _) mem order pos ?_
  intro color
  rw [← input]
  exact (congrArg (fun z : ℂ => ‖z‖) (eq (List.ofFn color))).symm.le.trans (jets color)

#print axioms anchor_ready
#print axioms real_below
#print axioms sampled_jet

end Hilbert16.CleanRoom.Background
