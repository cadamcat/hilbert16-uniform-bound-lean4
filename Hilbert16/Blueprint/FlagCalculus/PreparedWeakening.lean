import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Pending.PreparedBoundsOutputTrans
import Hilbert16.Blueprint.Systems
/-! # Prepared transports on overlaid output demands -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Restrict to the labels and uses of `W` on the same test. The shorter
backward interval puts each requested point in its original room in `S`.
The raw domains, threshold, jets and lifts stay fixed.
Source: 03-separation.tex:91–112,132–147 and 04-calculus.tex:46–57,95–109. -/
def PacketEvaluation.ofWeakenLabels {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    (hSO : S.Refines O) (hWO : W.Refines O)
    (hlabels : W.labels ⊆ S.labels)
    (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    (hB : W.backstep ≤ S.backstep)
    (E : PacketEvaluation Q (T.weaken hSO)) :
    PacketEvaluation Q (T.weaken hWO) where
  domain := E.domain
  domain_open := E.domain_open
  raw := E.raw
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  requested_band := fun sign j α h _ hz =>
    E.requested_band sign j α (hlabels h)
      ⟨T.ownerRegion_weaken_mono hWO hSO hB _ _ _ hz.1,
        (sub_le_sub_left hB _).trans hz.2.1, hz.2.2⟩
  lift := E.lift
  root_lifts := E.root_lifts
  raw_lift := E.raw_lift
  background := fun sign j l =>
    (E.background sign j l).restrict (fun z hz => T.weaken_domain_mono hWO hSO hB hz)
  logarithm := fun sign j l =>
    (E.logarithm sign j l).restrict (fun z hz => T.weaken_domain_mono hWO hSO hB hz)
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := fun sign j l z hz =>
    E.background_identity sign j l z (T.weaken_domain_mono hWO hSO hB hz)
  logarithm_identity := fun sign j l z hz =>
    E.logarithm_identity sign j l z (T.weaken_domain_mono hWO hSO hB hz)
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw := E.backgroundRaw
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  raw_terminal_lift := E.raw_terminal_lift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := fun l sign j z hz =>
    E.background_zero_prefix l sign j (T.weaken_domain_mono hWO hSO hB hz)
  background_zero_value := fun l sign j word z hz =>
    E.background_zero_value l sign j word z (T.weaken_domain_mono hWO hSO hB hz)
  requested_domains := by
    intro u hu hu'
    have hT := E.requested_domains u (huses u hu) hu'
    cases hn : u.backgroundNode <;> simp only [hn] at hT ⊢ <;>
      exact fun _ hz => hT
        ⟨T.ownerRegion_weaken_mono hWO hSO hB _ _ _ hz.1,
          (sub_le_sub_left hB _).trans hz.2.1, hz.2.2⟩
  cutoffDomain := E.cutoffDomain
  cutoff := E.cutoff

@[simp] theorem PacketEvaluation.ofWeakenLabels_lift {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    (hSO : S.Refines O) (hWO : W.Refines O)
    (hlabels : W.labels ⊆ S.labels)
    (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses) (hB : W.backstep ≤ S.backstep)
    (E : PacketEvaluation Q (T.weaken hSO)) :
    (E.ofWeakenLabels hSO hWO hlabels huses hB).lift = E.lift := rfl

theorem PacketRequest.GrowthExtension.refl {m n k : ℕ} {b : Space n}
    (R : PacketRequest m n k b) : R.GrowthExtension R :=
  ⟨R.refines_refl, rfl, Set.Subset.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem PacketRequest.GrowthExtension.trans {m n k : ℕ} {b : Space n}
    {L R S : PacketRequest m n k b} (h₁ : L.GrowthExtension R) (h₂ : R.GrowthExtension S) :
    L.GrowthExtension S :=
  ⟨h₁.refines.trans h₂.refines, h₂.retainedJoins.trans h₁.retainedJoins,
    h₁.derivatives.trans h₂.derivatives, h₂.maximumJoinEpsilon.trans h₁.maximumJoinEpsilon,
    h₂.normalizations.trans h₁.normalizations, h₂.jetOrder.trans h₁.jetOrder,
    h₂.taylorOrder.trans h₁.taylorOrder, h₂.backstep.trans h₁.backstep,
    h₂.angularBufferPowers.trans h₁.angularBufferPowers,
    h₂.safeIntervalLength.trans h₁.safeIntervalLength,
    h₂.collarWindowConstant.trans h₁.collarWindowConstant⟩

/-- Raising the minimum side weight is a growth extension. -/
theorem PacketRequest.growthExtension_raiseSideWeight {m n k : ℕ} {b : Space n}
    (R : PacketRequest m n k b) (W : ℝ) : R.GrowthExtension (R.raiseSideWeight W) :=
  ⟨⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_max_left _ _, fun _ => le_rfl,
    fun _ h => h, Subset.rfl, le_rfl, le_rfl, le_rfl, Subset.rfl, Subset.rfl, fun _ h => h⟩,
    rfl, Subset.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A weakening to a request with the same backstep keeps every room point: the rooms start at
the common start, which is the cut. -/
theorem PacketTest.mem_weaken_domain_of_backstep {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R O : PacketRequest m n k b} (T : PacketTest F n b O) (h : R.Refines O)
    (hB : R.backstep = O.backstep) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) :
    z ∈ ((T.weaken h).geometry.room sign j).domain := by
  rw [T.weaken_domain h]
  refine ⟨hz, ?_⟩
  show T.workingAnchor - R.backstep < z.re
  rw [hB, ← T.geometry_backstep, ← T.geometry.common_start sign j]
  exact hz.1

section Transport

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Q W : PacketCore Tag F n b}

/-- A forward evaluation of a preparation on every test whose request is refined by the prepared
request. The output lives on the same test with the overlay of the demand onto the test's request;
the overlay keeps the test's backstep, so the output has the rooms of the test.
Source: 04-calculus.tex:46–54,245–313. -/
abbrev PreparedOverlayEvaluate (C Q : PacketCore Tag F n b)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)) :=
  ∀ (R O : PacketRequest m n k b) (hPO : (prepare R).Refines O) (T : PacketTest F n b O),
    PacketEvaluation C T →
      PacketEvaluation Q (T.weaken (PacketRequest.overlay_refines_right ((refines R).trans hPO)))

/-- The output evaluation of a prepared forward evaluation on a base test,
placed on the overlay of the demand onto the base request. Every domain,
representative, jet and lift is the one the forward evaluation supplies on the base test. -/
def preparedOverlayEvaluation
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (evaluate : PreparedOverlayEvaluate C Q prepare refines)
    {R O : PacketRequest m n k b} (hPO : (prepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation C T) :
    PacketEvaluation Q
      (T.weaken (PacketRequest.overlay_refines_right ((refines R).trans hPO))) :=
  evaluate R O hPO T E

/-- Request-level growth transport. On any controlled base family on which the
prepared labels of `L` grow at `K`, the output labels of `L` grow at
`growth L K`, on the same family with the output evaluations.
Source: 03-separation.tex:93–103; 04-calculus.tex:245–313. -/
def PreparedGrowthTransport
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (evaluate : PreparedOverlayEvaluate C Q prepare refines)
    (growth : PacketRequest m n k b → ℝ → ℝ) : Prop :=
  ∀ (ι : Type) (R O : PacketRequest m n k b) (hPO : (prepare R).Refines O)
    (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (L : PacketRequest m n k b) (K : ℝ), L.GrowthExtension R →
    PacketLabelGrowth A_base E_base (prepare L) K →
    PacketLabelGrowth
      (A_base.weaken (PacketRequest.overlay_refines_right ((refines R).trans hPO)) rfl)
      (fun i => preparedOverlayEvaluation prepare refines evaluate hPO (E_base i)) L (growth L K)

/-- Transport of full differentiated bounds. On any controlled base family
with differentiated bounds, whose prepared labels grow at `K`, and whose
request has minimum side weight at least `sideNeed R K`, the output
evaluations on the same family have differentiated bounds. The side weight is
the finite narrowing that absorbs the logarithmic losses of the outer labels.
The output bounds keep the safe columns, the loss control, the cutoff sources
and the reserved join precision of the base (`PreparedBoundsOutput`).
Source: 03-separation.tex:93–103,132–147,187–204; 04-calculus.tex:245–313,407–424. -/
def PreparedBoundsTransport
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (evaluate : PreparedOverlayEvaluate C Q prepare refines)
    (sideNeed : PacketRequest m n k b → ℝ → ℝ) : Prop :=
  ∀ (ι : Type) (R O : PacketRequest m n k b) (hPO : (prepare R).Refines O)
    (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i)) (K : ℝ)
    (B : DifferentiatedPacketBounds A_base E_base),
    PacketLabelGrowth A_base E_base (prepare R) K →
    sideNeed R K ≤ R.minimumSideWeight →
    ∃ B' : DifferentiatedPacketBounds
      (A_base.weaken (PacketRequest.overlay_refines_right ((refines R).trans hPO)) rfl)
      (fun i => preparedOverlayEvaluation prepare refines evaluate hPO (E_base i)),
      PreparedBoundsOutput B B'

/-- The identity forward evaluation returns the actual evaluation, restricted to the rooms of the
trivial weakening. -/
def identityEvaluate (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (T : PacketTest F n b R) (E : PacketEvaluation C T) :
    PacketEvaluation C (T.weaken R.refines_refl) :=
  E.weaken R.refines_refl

/-- The same evaluation with its coverage read from its own window on. Placing an
evaluation on an overlay of the same test does this, so composite evaluations do it too.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
def PacketEvaluation.windowed {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) : PacketEvaluation C T :=
  { E with
    coverageThreshold := T.windowThreshold E.coverageThreshold
    coverage_ready := PacketTest.windowThreshold_eventually E.coverage_ready
    requested_band := fun sign j α h =>
      (PacketTest.admittedRegion_windowThreshold rfl (fun _ hz => hz)).trans
        (E.requested_band sign j α h)
    requested_domains := by
      intro u hu hu'
      have hT := E.requested_domains u hu hu'
      cases hn : u.backgroundNode <;>
        simp only [hn] at hT ⊢ <;>
        exact (PacketTest.admittedRegion_windowThreshold rfl (fun _ hz => hz)).trans hT }

/-- Restricting the time interval preserves each chosen determination.
See 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109. -/
@[simp] theorem PacketEvaluation.windowed_lift {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketEvaluation C T) :
    E.windowed.lift = E.lift := rfl

/-- Composite forward evaluation: the second evaluation applied to the first.
See 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109. -/
def compEvaluate
    (prepM : PacketRequest m n k b → PacketRequest m n k b)
    (refM : ∀ R : PacketRequest m n k b, R.Refines (prepM R))
    (evalM : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b (prepM R)),
      PacketEvaluation C T → PacketEvaluation Q (T.weaken (refM R)))
    (prepN : PacketRequest m n k b → PacketRequest m n k b)
    (refN : ∀ R : PacketRequest m n k b, R.Refines (prepN R))
    (evalN : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b (prepN R)),
      PacketEvaluation Q T → PacketEvaluation W (T.weaken (refN R)))
    (R : PacketRequest m n k b) (T : PacketTest F n b (prepM (prepN R)))
    (E : PacketEvaluation C T) :
    PacketEvaluation W (T.weaken ((refN R).trans (refM (prepN R)))) :=
  evalN R (T.weaken (refM (prepN R))) (evalM (prepN R) T E).windowed

/-- The identity forward evaluation on a base test: the actual evaluation on the overlay. -/
def identityOverlayEvaluate (C : PacketCore Tag F n b) :
    PreparedOverlayEvaluate C C id PacketRequest.refines_refl :=
  fun R _ hPO _ E => E.weaken (PacketRequest.overlay_refines_right (R.refines_refl.trans hPO))

/-- Composite forward evaluation on a base test: the first evaluation on the base test, then the
second on the same test with the first overlay. -/
def compOverlayEvaluate
    {prepM : PacketRequest m n k b → PacketRequest m n k b}
    {refM : ∀ R : PacketRequest m n k b, R.Refines (prepM R)}
    (evalM : PreparedOverlayEvaluate C Q prepM refM)
    {prepN : PacketRequest m n k b → PacketRequest m n k b}
    {refN : ∀ R : PacketRequest m n k b, R.Refines (prepN R)}
    (evalN : PreparedOverlayEvaluate Q W prepN refN) :
    PreparedOverlayEvaluate C W (fun R => prepM (prepN R))
      (fun R => (refN R).trans (refM (prepN R))) :=
  fun R O hPO T E =>
    evalN R ((prepN R).overlay O)
      (PacketRequest.overlay_refines_left (PacketRequest.refines_refl _)
        ((refM (prepN R)).trans hPO))
      (T.weaken (PacketRequest.overlay_refines_right ((refM (prepN R)).trans hPO)))
      (evalM (prepN R) O hPO T E)

/-- The identity transports request-level growth literally. -/
theorem PreparedGrowthTransport.identity (C : PacketCore Tag F n b) :
    PreparedGrowthTransport (C := C) (Q := C) id PacketRequest.refines_refl
      (identityOverlayEvaluate C) (fun _ K => K) := by
  intro ι R O hPO A_base E_base L K _ hG
  obtain ⟨H, hH, hG⟩ := hG
  have hbelow : ∀ i sign (j : Fin m) z,
      z ∈ (((A_base.test i).weaken
        (PacketRequest.overlay_refines_right (R.refines_refl.trans hPO))).geometry.room
          sign j).belowSide →
        z ∈ ((A_base.test i).geometry.room sign j).belowSide :=
    fun i _ _ _ hz => ⟨(A_base.test i).weaken_domain_subset _ hz.1, hz.2⟩
  have hfringe : ∀ i sign (j : Fin m) z,
      z ∈ (((A_base.test i).weaken
        (PacketRequest.overlay_refines_right (R.refines_refl.trans hPO))).geometry.room
          sign j).fringe →
        z ∈ ((A_base.test i).geometry.room sign j).fringe :=
    fun i _ _ _ hz => (A_base.test i).weaken_fringe_subset _ hz
  let h := PacketRequest.overlay_refines_right (R.refines_refl.trans hPO)
  have old (i : ι) := (A_base.test i).ownerRegion_weaken_subset h
  refine ⟨H, hH, ?_, ?_, ?_, ?_⟩
  · intro i sign j α word hw z hz
    exact hG.raw_growth i sign j α word hw z
      ⟨⟨hbelow i sign j z hz.1.1, hz.1.2⟩, PacketTest.mainDemandAt_mono (old i) hz.2⟩
  · intro i sign j α word hw z hz hd
    exact hG.side_growth i sign j α word hw z ⟨hfringe i sign j z hz.1, hz.2⟩
      (PacketTest.mainDemandAt_mono (old i) hd)
  · intro i sign j α l hl word hw z hz hr hd
    obtain ⟨v,hv,hs,hb,ha,ho,hz'⟩ := hd
    exact hG.background_raw_growth i sign j α l hl word hw z (hbelow i sign j z hz) hr
      ⟨v,hv,hs,hb,ha,ho,old i _ _ _ hz'⟩
  · intro i sign j α l hl word hw z hz hr hd
    obtain ⟨v,hv,hs,hb,ha,ho,hz'⟩ := hd
    exact hG.background_raw_side i sign j α l hl word hw z (hfringe i sign j z hz) hr
      ⟨v,hv,hs,hb,ha,ho,old i _ _ _ hz'⟩

/-- Growth transports compose. -/
theorem PreparedGrowthTransport.comp
    {prepM : PacketRequest m n k b → PacketRequest m n k b}
    {refM : ∀ R : PacketRequest m n k b, R.Refines (prepM R)}
    {evalM : PreparedOverlayEvaluate C Q prepM refM}
    {growthM : PacketRequest m n k b → ℝ → ℝ}
    {prepN : PacketRequest m n k b → PacketRequest m n k b}
    {refN : ∀ R : PacketRequest m n k b, R.Refines (prepN R)}
    {evalN : PreparedOverlayEvaluate Q W prepN refN}
    {growthN : PacketRequest m n k b → ℝ → ℝ}
    (hM : PreparedGrowthTransport prepM refM evalM growthM)
    (hN : PreparedGrowthTransport prepN refN evalN growthN)
    (hNext : ∀ L R, L.GrowthExtension R → (prepN L).GrowthExtension (prepN R)) :
    PreparedGrowthTransport (fun R => prepM (prepN R))
      (fun R => (refN R).trans (refM (prepN R)))
      (compOverlayEvaluate evalM evalN)
      (fun L K => growthN L (growthM (prepN L) K)) := by
  intro ι R O hPO A_base E_base L K hL hG
  exact hN ι R ((prepN R).overlay O)
    (PacketRequest.overlay_refines_left (PacketRequest.refines_refl _) ((refM (prepN R)).trans hPO))
    _ _ L _ hL (hM ι (prepN R) O hPO A_base E_base (prepN L) K (hNext L R hL) hG)

/-- Bounds transports compose; the composite needs the side weight of both. -/
theorem PreparedBoundsTransport.comp
    {prepM : PacketRequest m n k b → PacketRequest m n k b}
    {refM : ∀ R : PacketRequest m n k b, R.Refines (prepM R)}
    {evalM : PreparedOverlayEvaluate C Q prepM refM}
    {growthM sideM : PacketRequest m n k b → ℝ → ℝ}
    {prepN : PacketRequest m n k b → PacketRequest m n k b}
    {refN : ∀ R : PacketRequest m n k b, R.Refines (prepN R)}
    {evalN : PreparedOverlayEvaluate Q W prepN refN}
    {sideN : PacketRequest m n k b → ℝ → ℝ}
    (hMg : PreparedGrowthTransport prepM refM evalM growthM)
    (hMb : PreparedBoundsTransport prepM refM evalM sideM)
    (hNb : PreparedBoundsTransport prepN refN evalN sideN)
    (hNside : ∀ R, (prepN R).minimumSideWeight = R.minimumSideWeight) :
    PreparedBoundsTransport (fun R => prepM (prepN R))
      (fun R => (refN R).trans (refM (prepN R)))
      (compOverlayEvaluate evalM evalN)
      (fun R K => max (sideM (prepN R) K) (sideN R (growthM (prepN R) K))) := by
  intro ι R O hPO A_base E_base K hB hG hside
  have hsideM : sideM (prepN R) K ≤ (prepN R).minimumSideWeight :=
    (le_max_left _ _).trans (hside.trans (hNside R).symm.le)
  have hsideN : sideN R (growthM (prepN R) K) ≤ R.minimumSideWeight :=
    (le_max_right _ _).trans hside
  obtain ⟨B₁, hcol₁⟩ := hMb ι (prepN R) O hPO A_base E_base K hB hG hsideM
  obtain ⟨B₂, hcol₂⟩ := hNb ι R ((prepN R).overlay O)
    (PacketRequest.overlay_refines_left (PacketRequest.refines_refl _) ((refM (prepN R)).trans hPO))
    _ _ _ B₁ (hMg ι (prepN R) O hPO A_base E_base (prepN R) K
      (PacketRequest.GrowthExtension.refl _) hG) hsideN
  exact ⟨B₂, hcol₁.trans hcol₂ fun i _ _ _ hz =>
    (A_base.test i).mem_weaken_domain_of_backstep
      (PacketRequest.overlay_refines_right ((refM (prepN R)).trans hPO)) rfl hz⟩

end Transport

end Hilbert16.Blueprint
