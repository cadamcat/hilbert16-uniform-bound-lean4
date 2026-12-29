import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.SlowBranch
import Hilbert16.CleanRoom.Calculus.ChartFramePull
import Hilbert16.CleanRoom.Calculus.InitialSlowBackgrounds
/-! # Charts with slow real backgrounds

The real backgrounds of the first chart are bounded analytic functions of the ordinary input alone. A
smaller room and an affine image of the ordinary coordinates keep their bounded jets along the strip tests,
and the real backgrounds of a slot of a solved graph are the old ones at the real branch.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–77,663–694,795–855,943–967,1089–1137`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

section Charts

variable {Tag Tag' : Type} {m n l k : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}

/-- A chart whose real backgrounds are those of another chart at an affine image of the ordinary input has
slow backgrounds together with that chart. Source: `04-calculus.tex:46–77,663–694,1089–1137`. -/
theorem SlowBackgrounds.of_image {C : PacketCore Tag F n b} {D : PacketCore Tag' F l c} (slow : SlowBackgrounds C)
    (M : OrdinaryImage b c) (inside : ∀ x ∈ D.realDomain, M.input k x ∈ C.realDomain)
    (same : ∀ x ∈ D.realDomain, D.realBackgroundFunction x = C.realBackgroundFunction (M.input k x)) :
    SlowBackgrounds D := by
  intro J
  obtain ⟨near, jets, room, slowly⟩ := slow J
  have own := realPart_neighbourhood D.ordinaryDomain_open D.ordinary_contains
  have freeInside : D.freeDomain ⊆ C.freeDomain := by
    intro v hv
    have h := inside (Fin.append c v) ((D.real_domain_product _).mpr
      ⟨by simpa only [Fin.append_left] using D.ordinary_contains, by simpa only [Fin.append_right] using hv⟩)
    simpa only [OrdinaryImage.input, Fin.append_right] using ((C.real_domain_product _).mp h).2
  have newRoom : RealNeighbourhood D (M.complex ⁻¹' near ∩ {z : ComplexSpace l | (fun j => (z j).re) ∈ D.ordinaryDomain}) :=
    ⟨(room.opened.preimage M.complex_continuous).inter own.1, ⟨by
      change M.complex (fun j => (c j : ℂ)) ∈ near
      rw [M.complex_real, M.real_germ]
      exact room.contains, own.2.1⟩, fun x hx => own.2.2 x hx.2⟩
  refine ⟨_, jets, newRoom, ?_⟩
  intro n₁ b₁ R₁ ι A jetOrder taylorOrder tuned O box compact fit range flat
  obtain ⟨K, H, positive, common, bound⟩ := slowly A jetOrder taylorOrder tuned (O.image M)
    (M.complex '' box) (compact.image M.complex_continuous)
    (image_subset_iff.mpr (fit.trans inter_subset_left))
    (fun i z hz => ⟨_, range i (O.half_subset hz), rfl⟩) (flat.image M)
  refine ⟨K, H, positive, common, fun i lower t before cut started ray ready r a low => ?_⟩
  have old := bound i lower t before cut started (fun s hs => freeInside (ray s hs)) ready r a low
  have germ : (fun s : ℝ => D.realBackgroundFunction (freePathInput (A.test i).path (O.reference i) s) r) =ᶠ[𝓝 t]
      fun s : ℝ => C.realBackgroundFunction (freePathInput (A.test i).path ((O.image M).reference i) s) r := by
    filter_upwards [eventually_gt_nhds before] with s past
    have real := freePathInput_mem newRoom fit range ray i past
    rw [same _ real, M.input_freePath]
    rfl
  rw [germ.iteratedDeriv_eq a]
  exact old

/-- The identity as an affine image. -/
def OrdinaryImage.id (b : Space n) : OrdinaryImage b b where
  base := 0
  matrix i j := if i = j then 1 else 0
  germ i := by simp

theorem OrdinaryImage.id_input (b : Space n) (x : Space (n + k)) : (OrdinaryImage.id b).input k x = x := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [OrdinaryImage.input, OrdinaryImage.real, OrdinaryImage.id]
  · simp [OrdinaryImage.input]

/-- A scalar with the frame of a chart on a smaller real room has its slow backgrounds. -/
theorem SlowBackgrounds.of_frame {C D : PacketCore Tag F n b} (slow : SlowBackgrounds C)
    (background : D.background = C.background) (lift : D.realLift = C.realLift)
    (inside : D.realDomain ⊆ C.realDomain) : SlowBackgrounds D :=
  slow.of_image (OrdinaryImage.id b) (fun x hx => by rw [OrdinaryImage.id_input]; exact inside hx)
    fun x hx => by rw [OrdinaryImage.id_input]; exact realBackground_of_frame background lift inside hx

theorem SlowBackgrounds.recut {C : PacketCore Tag F n b} (slow : SlowBackgrounds C) {U : Set (Space n)}
    {W : Set (Space k)} (inside : Inside C U W) : SlowBackgrounds (recut C U W inside) :=
  slow.of_frame rfl rfl inside.2.2.2

end Charts

section Slots

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

end Slots

end Hilbert16.CleanRoom
