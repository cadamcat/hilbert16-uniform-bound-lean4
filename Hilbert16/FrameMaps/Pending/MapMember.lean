import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameGrowthControl
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
/-! # A map applied to one member of a family on an overlay

Source: 03-separation.tex:93–103,174–204; 04-calculus.tex:245–313,407–429.
-/

noncomputable section

namespace Hilbert16.FrameMaps

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A request refining `S` refines the frame overlay of `S` on `Q`, when `S` refines `Q`: the
finite demands and the normalizations come from the first refinement, the numerical controls
of the frame overlay are those of `Q`. -/
private theorem refines_frameOverlay_of {R S Q : PacketRequest m n k b}
    (hRS : R.Refines S) (hSQ : S.Refines Q) : R.Refines (S.frameOverlay Q) := by
  have hRQ : R.Refines Q := hRS.trans hSQ
  rcases hRS with ⟨hlabels, _, hderivatives, huses, _, _, htransitions, hnorm, _, _, _, _, _⟩
  rcases hRQ with ⟨_, hjoins, _, _, hsideWeight, hjoinEpsilon, _, _, hjetOrder, htaylorOrder,
    hbackstep, hsmaller, hlarger⟩
  exact ⟨hlabels, hjoins, hderivatives, huses, hsideWeight, hjoinEpsilon, htransitions, hnorm,
    hjetOrder, htaylorOrder, hbackstep, hsmaller, hlarger⟩

/-- The overlay of a request on the frame overlay of a common base is the frame overlay of the
request itself, once the two have the same labels, uses, transitions, words and normalizations. -/
private theorem overlay_frameOverlay_eq_of (S R₁ R O : PacketRequest m n k b)
    (hN : R₁.normalizations = R.normalizations) (hS : S.labels = R.labels)
    (hT : S.transitions = R.transitions) (hU : S.domainUses = R.domainUses)
    (hD : S.derivatives = R.derivatives) :
    S.overlay (R₁.frameOverlay O) = R.frameOverlay O := by
  unfold PacketRequest.overlay PacketRequest.frameOverlay
  congr 1

/-- Transport of an output family along an equality of its requests. Once the two requests are
identified, the two weakened families are the same family, so evaluations, bounds, and label
growth carry over unchanged. -/
theorem family_transport_with_threshold {C Q : PacketCore Tag F n b} {O X Y : PacketRequest m n k b}
    {κ : Type} {R₀ : PacketRequest m n k b} {A₀ : ControlledPacketTests F b R₀ κ}
    {E₀ : ∀ i, PacketEvaluation C (A₀.test i)}
    (hXY : X = Y) (A : ControlledPacketTests F b O κ)
    (hX : X.Refines O) (htX : X.taylorOrder = O.taylorOrder)
    (hY : Y.Refines O) (htY : Y.taylorOrder = O.taylorOrder)
    (B₀ : DifferentiatedPacketBounds A₀ E₀)
    (E₁ : ∀ i, PacketEvaluation Q ((A.weaken hX htX).test i))
    (B₁ : DifferentiatedPacketBounds (A.weaken hX htX) E₁)
    (hout : PreparedBoundsOutput B₀ B₁) (hcross : CrossFactorTransport B₀ B₁) :
    ∃ (E' : ∀ i, PacketEvaluation Q ((A.weaken hY htY).test i))
      (B' : DifferentiatedPacketBounds (A.weaken hY htY) E'),
      (∀ i sign j, (E' i).lift sign j = (E₁ i).lift sign j) ∧
      (∀ i, HEq (E' i) (E₁ i)) ∧
      PreparedBoundsOutput B₀ B' ∧ CrossFactorTransport B₀ B' ∧ B'.threshold = B₁.threshold ∧
      ∀ (L : PacketRequest m n k b) (K : ℝ),
        PacketLabelGrowth (A.weaken hX htX) E₁ L K → PacketLabelGrowth (A.weaken hY htY) E' L K := by
  subst hXY
  exact ⟨E₁, B₁, fun _ _ _ => rfl, fun _ => HEq.rfl, hout, hcross, rfl, fun _ _ h => h⟩

private theorem family_transport {C Q : PacketCore Tag F n b} {O X Y : PacketRequest m n k b}
    {κ : Type} {R₀ : PacketRequest m n k b} {A₀ : ControlledPacketTests F b R₀ κ}
    {E₀ : ∀ i, PacketEvaluation C (A₀.test i)}
    (hXY : X = Y) (A : ControlledPacketTests F b O κ)
    (hX : X.Refines O) (htX : X.taylorOrder = O.taylorOrder)
    (hY : Y.Refines O) (htY : Y.taylorOrder = O.taylorOrder)
    (B₀ : DifferentiatedPacketBounds A₀ E₀)
    (E₁ : ∀ i, PacketEvaluation Q ((A.weaken hX htX).test i))
    (B₁ : DifferentiatedPacketBounds (A.weaken hX htX) E₁)
    (hout : PreparedBoundsOutput B₀ B₁) (hcross : CrossFactorTransport B₀ B₁) :
    ∃ (E' : ∀ i, PacketEvaluation Q ((A.weaken hY htY).test i))
      (B' : DifferentiatedPacketBounds (A.weaken hY htY) E'),
      (∀ i sign j, (E' i).lift sign j = (E₁ i).lift sign j) ∧
      PreparedBoundsOutput B₀ B' ∧ CrossFactorTransport B₀ B' ∧
      ∀ (L : PacketRequest m n k b) (K : ℝ),
        PacketLabelGrowth (A.weaken hX htX) E₁ L K → PacketLabelGrowth (A.weaken hY htY) E' L K := by
  obtain ⟨E', B', lifts, _, output, cross, _, growth⟩ :=
    family_transport_with_threshold hXY A hX htX hY htY B₀ E₁ B₁ hout hcross
  exact ⟨E', B', lifts, output, cross, growth⟩

#print axioms family_transport_with_threshold

/-- Label growth reads only the labels, uses and words of a request, so a request of the same shape
has the same label growth at each constant. -/
private theorem packetLabelGrowth_of_sameShape {C : PacketCore Tag F n b}
    {R L L' : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {K : ℝ}
    (h : L.SameGrowthShape L') (hL' : PacketLabelGrowth A E L' K) :
    PacketLabelGrowth A E L K := by
  unfold PacketLabelGrowth at hL' ⊢
  obtain ⟨H, hcmp, hAt⟩ := hL'
  obtain ⟨hl, hu, -, hd⟩ := h
  have hmain : ∀ i sign α z, (A.test i).MainDemandAt L sign α z →
      (A.test i).MainDemandAt L' sign α z := by
    intro i sign α z h
    unfold PacketTest.MainDemandAt at h ⊢
    rw [← hl, ← hu]
    exact h
  have hback : ∀ i l sign α z, (A.test i).BackgroundDemandAt L l sign α z →
      (A.test i).BackgroundDemandAt L' l sign α z := by
    intro i l sign α z h
    unfold PacketTest.BackgroundDemandAt at h ⊢
    rw [← hu]
    exact h
  refine ⟨H, hcmp, ?_, ?_, ?_, ?_⟩
  · intro i sign j α word hword z hz
    exact hAt.raw_growth i sign j α word (by rw [← hd]; exact hword) z
      ⟨hz.1, hmain i sign _ z hz.2⟩
  · intro i sign j α word hword z hz hdem
    exact hAt.side_growth i sign j α word (by rw [← hd]; exact hword) z hz
      (hmain i sign _ z hdem)
  · intro i sign j α l hbg word hword z hz hr hdem
    obtain ⟨u, hu', hs, hb, hlab⟩ := hbg
    exact hAt.background_raw_growth i sign j α l
      ⟨u, by rw [← hu]; exact hu', hs, hb, hlab⟩ word (by rw [← hd]; exact hword) z hz hr
      (hback i l sign _ z hdem)
  · intro i sign j α l hbg word hword z hz hr hdem
    obtain ⟨u, hu', hs, hb, hlab⟩ := hbg
    exact hAt.background_raw_side i sign j α l
      ⟨u, by rw [← hu]; exact hu', hs, hb, hlab⟩ word (by rw [← hd]; exact hword) z hz hr
      (hback i l sign _ z hdem)

/- Proof sketch. Write `R'' := M.raised G R`, `R₁ := M.prepare R''`, `A₁ := A.weaken (frameOverlay_refines_right hR₁) rfl`
(request `R₁.frameOverlay O`) and `hPO : R₁.Refines (R₁.frameOverlay O)` (as `PacketRequest.overlay_refines_left PacketRequest.refines_refl hR₁`,
Pending/OverlayRefinesLeft.lean, with the normalizations of `R₁`).
- Evaluations: `E' i := preparedOverlayEvaluation M.prepare M.refines M.evaluateOn hPO (E₀ i)`
  (PreparedWeakening.lean:89). Its family is `A₁.weaken (overlay_refines_right ((M.refines R'').trans hPO)) rfl`, whose
  request `R''.overlay (R₁.frameOverlay O)` is `R.frameOverlay O` (an overlay takes the labels, uses, transitions and words of its
  first request and every other field of its second, OverlayRequests.lean:55–62; `raiseSideWeight` changes only the side
  weight; the normalizations are `R₁`'s, which are `R`'s by `M.controlsSame`, Blueprint/FrameOverlay.lean) and whose tests are `A`'s weakened once (`PacketTest.weaken_trans` is `rfl`); identify the two families and
  their tests (by `rfl`, or `cases` on the requests' fields as in OverlayRefinesRight.lean). Lifts: `M.lifts`
  (`ofWeakenLabels` and `weaken` keep `lift`).
- Bounds: `hM ι R'' (R₁.frameOverlay O) hPO A₁ E₀ (G R₁) B₀ (hgrowth R₁ hPO) hside` with
  `hside : M.sideNeed R'' (G R₁) ≤ R''.minimumSideWeight`: `M.prepare_raiseSideWeight` and `hG` give
  `G R₁ = G (M.prepare R)` (raising the side weight keeps labels, uses, transitions and words), then
  `M.sideNeed_raiseSideWeight` and `PacketRequest.raiseSideWeight` (`minimumSideWeight := max _ w`). It returns `B'` with
  `PreparedBoundsOutput B₀ B'` and `CrossFactorTransport B₀ B'`.
- Growth at `L ⊑ R.frameOverlay O`: let `L* := L.overlay R''` (same labels, uses, transitions and words as `L`, the controls
  of `R''`), so `L*.GrowthExtension R''` (its finite demands are inside `R.frameOverlay O`'s, which are `R''`'s; its controls
  are `R''`'s). `M.growthOfBase ι R'' (R₁.frameOverlay O) hPO A₁ E₀ L* (G (M.prepare L*))` with the base growth
  `hgrowth (M.prepare L*) _` (`M.prepare_growthExtension` gives `(M.prepare L*).GrowthExtension R₁`, so it refines
  `R₁ ⊑ R₁.frameOverlay O`) gives growth of `E'` at `L*` with constant `M.growthTransport L* (G (M.prepare L*))`. This equals
  `M.growthTransport L (G (M.prepare L))` by `hMinv L* L` (same shape) and `hG` on `M.prepare L*`, `M.prepare L` (same
  shape by `hMinv`); `PacketLabelGrowth` at `L*` is the statement at `L` (it reads only labels, words and background
  uses, PacketBounds.lean:294–331).
Source: 03-separation.tex:93–103,174–204; 04-calculus.tex:245–313,407–429. -/
/-- **A map applied to one member on an overlay.** Let `M` be a full map with the factor-transport sidecar whose
growth constant and preparation read only the shape of a request, and `G` a growth constant of the same kind. On a
family weakened to the overlay of the map's preparation of the raised request `M.raised G R`, evaluations of the map's
source with differentiated bounds and with label growth at `G` give, on the family weakened to `R.frameOverlay O`,
evaluations of the map's output with the same lifts, label growth at `M.growthTransport L (G (M.prepare L))`, and bounds
that keep the base's columns, losses, sources and joins and transport its factor bounds at every modulus.
Source: 03-separation.tex:93–103,174–204; 04-calculus.tex:245–313,407–429. -/
theorem mapOverlayMember_exists {P Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap P Q) (hM : PreparedScaleLossTransport M)
    (hMinv : M.GrowthControlInvariant) (G : PacketRequest m n k b → ℝ)
    (hG : ∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' → G L = G L')
    (R O : PacketRequest m n k b) (hR₁ : (M.prepare (M.raised G R)).Refines O)
    (hR : R.Refines O) {κ : Type} (A : ControlledPacketTests F b O κ)
    (E₀ : ∀ i, PacketEvaluation P
      ((A.weaken (PacketRequest.frameOverlay_refines_right hR₁) rfl).test i))
    (B₀ : DifferentiatedPacketBounds (A.weaken (PacketRequest.frameOverlay_refines_right hR₁) rfl) E₀)
    (hgrowth : ∀ L : PacketRequest m n k b,
      L.Refines ((M.prepare (M.raised G R)).frameOverlay O) →
        PacketLabelGrowth (A.weaken (PacketRequest.frameOverlay_refines_right hR₁) rfl) E₀ L (G L)) :
    ∃ (E' : ∀ i, PacketEvaluation Q
        ((A.weaken (PacketRequest.frameOverlay_refines_right hR) rfl).test i))
      (B' : DifferentiatedPacketBounds (A.weaken (PacketRequest.frameOverlay_refines_right hR) rfl) E'),
      (∀ i sign j, (E' i).lift sign j = (E₀ i).lift sign j) ∧
      (∀ L : PacketRequest m n k b, L.Refines (R.frameOverlay O) →
        PacketLabelGrowth (A.weaken (PacketRequest.frameOverlay_refines_right hR) rfl) E' L
          (M.growthTransport L (G (M.prepare L)))) ∧
      PreparedBoundsOutput B₀ B' ∧ CrossFactorTransport B₀ B' := by
  have hPO : (M.prepare (M.raised G R)).Refines
      ((M.prepare (M.raised G R)).frameOverlay O) :=
    refines_frameOverlay_of (PacketRequest.refines_refl _) hR₁
  have hraise : M.prepare (M.raised G R) =
      (M.prepare R).raiseSideWeight (M.sideNeed R (G (M.prepare R))) :=
    M.prepare_raiseSideWeight R _
  have hGR : G (M.prepare (M.raised G R)) = G (M.prepare R) :=
    hG _ _ (by rw [hraise]; exact ⟨rfl, rfl, rfl, rfl⟩)
  have hsideR : M.sideNeed (M.raised G R) (G (M.prepare R)) =
      M.sideNeed R (G (M.prepare R)) :=
    M.sideNeed_raiseSideWeight R _ _
  have hside : M.sideNeed (M.raised G R) (G (M.prepare (M.raised G R))) ≤
      (M.raised G R).minimumSideWeight := by
    rw [hGR, hsideR]
    exact le_max_right _ _
  have hN : (M.prepare (M.raised G R)).normalizations = R.normalizations :=
    (M.controlsSame (M.raised G R)).normalizations
  have hXY := overlay_frameOverlay_eq_of (M.raised G R) (M.prepare (M.raised G R)) R O hN
    rfl rfl rfl rfl
  obtain ⟨B₁, hout, hcross⟩ := hM κ (M.raised G R) _ hPO
    (A.weaken (PacketRequest.frameOverlay_refines_right hR₁) rfl) E₀
    (G (M.prepare (M.raised G R))) B₀ (hgrowth _ hPO) hside
  obtain ⟨E', B', hlift, hout', hcross', hfam⟩ := family_transport hXY A
    ((PacketRequest.overlay_refines_right ((M.refines (M.raised G R)).trans hPO)).trans
      (PacketRequest.frameOverlay_refines_right hR₁))
    rfl (PacketRequest.frameOverlay_refines_right hR) rfl B₀
    (fun i => preparedOverlayEvaluation M.prepare M.refines M.evaluateOn hPO (E₀ i)) B₁ hout hcross
  have hL₁ : ∀ i, (preparedOverlayEvaluation M.prepare M.refines M.evaluateOn hPO (E₀ i)).lift =
      (E₀ i).lift :=
    fun i => M.evaluateOverlay_lift hPO (E₀ i)
  refine ⟨E', B', fun i sign j => (hlift i sign j).trans (congrFun (congrFun (hL₁ i) sign) j),
    ?_, hout', hcross'⟩
  intro L hL
  have hLR : (L.overlay (M.raised G R)).Refines (M.raised G R) :=
    ⟨hL.1, Finset.Subset.refl _, hL.2.2.1, hL.2.2.2.1, le_rfl, fun _ => le_rfl,
      hL.2.2.2.2.2.2.1, Finset.Subset.refl _, le_rfl, le_rfl, le_rfl, Set.Subset.rfl,
      Set.Subset.rfl, fun _ h => h⟩
  have hGE : (L.overlay (M.raised G R)).GrowthExtension (M.raised G R) :=
    ⟨hLR, rfl, hL.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hbase : PacketLabelGrowth (A.weaken (PacketRequest.frameOverlay_refines_right hR₁) rfl) E₀
      (M.prepare (L.overlay (M.raised G R))) (G (M.prepare (L.overlay (M.raised G R)))) :=
    hgrowth _ ((M.prepare_growthExtension _ _ hGE).refines.trans hPO)
  have hstar := M.growthOfBase κ (M.raised G R) _ hPO
    (A.weaken (PacketRequest.frameOverlay_refines_right hR₁) rfl) E₀ (L.overlay (M.raised G R))
    (G (M.prepare (L.overlay (M.raised G R)))) hGE hbase
  have hYL := hfam (L.overlay (M.raised G R)) _ hstar
  have hinv := hMinv (L.overlay (M.raised G R)) L ⟨rfl, rfl, rfl, rfl⟩
  have hK : M.growthTransport (L.overlay (M.raised G R))
      (G (M.prepare (L.overlay (M.raised G R)))) = M.growthTransport L (G (M.prepare L)) := by
    rw [hinv.1, hG _ _ hinv.2]
  rw [← hK]
  exact packetLabelGrowth_of_sameShape
    (show L.SameGrowthShape (L.overlay (M.raised G R)) from ⟨rfl, rfl, rfl, rfl⟩) hYL

end Hilbert16.FrameMaps
