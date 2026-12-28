import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.SourceTuples
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.ResponseGrowth
import Hilbert16.OneRateLayers.PathSupply.Pending.EvalCongr
/-! # Growth on the inward portion of the root room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology

/-- A planned response keeps the root points from the real ray to the
side beyond its ready threshold. The root ray and the retained side
give the needed open-room inequalities. Source: `03-separation.tex:91–112,114–118`,
`04-calculus.tex:46–77,108–122`. -/
theorem FlagPacketResponse.root_belowSide_of_nonnegative
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} (O : FlagPacketResponse A seed)
    (i : ι) (sign : Bool) {z : ℂ}
    (inside : z ∈ ((A.test i).geometry.room sign C.firstBand).belowSide)
    (height : 0 ≤ signedHeight sign z) (ready : O.threshold.Ready (A.test i).path z.re) :
    z ∈ ((O.family.test i).geometry.room sign C.firstBand).belowSide := by
  let old := (A.test i).geometry.room sign C.firstBand
  let new := (O.family.test i).geometry.room sign C.firstBand
  have realPoint := O.full_forward_ray i z.re ((A.test i).cut_lt_re_of_mem_room inside.1)
    ready sign
  have after : new.start < z.re := by simpa only [Complex.ofReal_re] using realPoint.1
  have lower : new.lower z.re < 0 := by
    simpa only [signedHeight, Complex.ofReal_im, Complex.ofReal_re, mul_zero] using realPoint.2.1
  have side : new.side z.re = old.side z.re :=
    (O.contours i sign C.firstBand z.re after inside.1.1).2
  have below : signedHeight sign z ≤ new.side z.re := side.symm ▸ inside.2
  have upper : new.side z.re < new.upper z.re :=
    (lt_add_of_pos_right _ (new.side_positive z.re after)).trans
      (new.ordered z.re after).2.2
  exact ⟨⟨after, lower.trans_le height, below.trans_lt upper⟩, below⟩

/-- At an input covered by both evaluations, retaining its lift preserves
every independent jet. Source: `04-calculus.tex:93–109,223–229`. -/
theorem jet_eq_of_same_input_lift {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d}
    {S S' : Set ℂ} {input input' : ℂ → ComplexSpace d}
    (E : LiftedEvaluation g S input) (E' : LiftedEvaluation g S' input') {z : ℂ}
    (hz : z ∈ S) (hz' : z ∈ S') (same : input z = input' z) (lift : E.lift = E'.lift)
    (word : List (ComplexDerivativeSlot d)) : E.jet word z = E'.jet word z := by
  obtain ⟨r, hr⟩ := E.sample_representative hz
  obtain ⟨s, hs⟩ := E'.sample_representative hz'
  let s' : RepresentativeAt g E.lift (input z) :=
    ⟨s.representative, same.symm ▸ s.contains, s.same_lift.trans lift.symm⟩
  have localEq := complexIndependentJet_eventuallyEq (RepresentativeAt.same_germ_SourceTuples r s') word
  calc
    E.jet word z = complexIndependentJet word (g.value r.representative) (input z) := hr word
    _ = complexIndependentJet word (g.value s.representative) (input z) := localEq.eq_of_nhds
    _ = complexIndependentJet word (g.value s.representative) (input' z) :=
      congrArg (complexIndependentJet word (g.value s.representative)) same
    _ = E'.jet word z := (hs word).symm

#print axioms FlagPacketResponse.root_belowSide_of_nonnegative

end Hilbert16.OneRateLayers
