import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
/-! # Scalar factor control from bounds on retained rooms -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint

private lemma retainedRoom_logPlusNorm_nonneg (z : ℂ) : 0 ≤ logPlusNorm z := by
  unfold logPlusNorm
  exact Real.log_nonneg (le_max_left 1 ‖z‖)

private lemma retainedRoom_budget_nonneg {a : ℝ} {w : ℂ} {V : ℝ}
    (h : |a| + logPlusNorm w ≤ V) : 0 ≤ V :=
  (add_nonneg (abs_nonneg a) (retainedRoom_logPlusNorm_nonneg w)).trans h

private lemma retainedRoom_affine_le {kappa K s : ℝ} (hK : K ≤ kappa) (hs : 0 ≤ s) :
    K * s + K ≤ kappa * s + kappa :=
  add_le_add (mul_le_mul_of_nonneg_right hK hs) hK

private lemma retainedRoom_const_le {kappa K s : ℝ}
    (hkappa : 0 ≤ kappa) (hK : K ≤ kappa) (hs : 0 ≤ s) : K ≤ kappa * s + kappa := by
  nlinarith

private lemma retainedRoom_budget_le {kappa V : ℝ} (hkappa : 1 ≤ kappa) (hV : 0 ≤ V) :
    V ≤ kappa * V + kappa := by
  nlinarith

/- Choose kappa = c0 = 1 + Kr + Kb + Kn before the scalar budget V.
At a cutoff point its current scale forces V >= 0. Locate a room for
its raw value with hdom and apply hraw there; copy the background and
normalization bounds. At a join apply the same estimates on each later
containing room; that room again forces V >= 0. The final scale clause
uses kappa >= 1. All clauses retain the same differentiated bounds. -/
/-- Bounds linear in the retained scales give fixed scalar cutoff and later-join
control. Raw domains may use any room retaining the label index.
Source: `03-separation.tex:174–204`; `04-calculus.tex:291–312,407–429`. -/
theorem numericalScaleDomination_of_retainedRoomBounds
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {core : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι)
    {Ev : ∀ i, PacketEvaluation core (T.test i)}
    (D : DifferentiatedPacketBounds T Ev)
    (Kr Kb Kn : ℝ) (hKr : 0 ≤ Kr) (hKb : 0 ≤ Kb) (hKn : 0 ≤ Kn)
    (hdom : ∀ i sign α z, z ∈ (Ev i).domain sign α →
      ∃ (roomSign : Bool) (j : Fin m), j.val ≤ α.1.val ∧
        z ∈ ((T.test i).geometry.room roomSign j).domain)
    (hraw : ∀ sign α, R.RequestedMainLabel sign α →
      ∀ i roomSign (j : Fin m) (z : ℂ) (s : ℝ), 0 ≤ s → j.val ≤ α.1.val →
      z ∈ ((T.test i).geometry.room roomSign j).domain →
      D.threshold.Ready (T.test i).path z.re → z ∈ (Ev i).domain sign α →
      (∀ l, j ≤ l →
        |(((T.test i).geometry.determination roomSign j).scale l z).re| +
          logPlusNorm (((T.test i).geometry.determination roomSign j).scale l z) ≤ s) →
      ∀ word ∈ R.derivatives,
        logPlusNorm (((Ev i).raw sign α).jet word z) ≤ Kr * s + Kr)
    (hbackgroundRaw : ∀ i roomSign (j : Fin m) (z : ℂ),
      z ∈ ((T.test i).geometry.room roomSign j).domain →
      ∀ sign (j' : Fin m) (α : Space j'.val) l,
      RequestedBackgroundLabel R sign j' α l → ∀ word ∈ R.derivatives,
      z ∈ (Ev i).backgroundRawDomain l sign ⟨j'.castSucc, α⟩ →
        logPlusNorm (((Ev i).backgroundRaw l sign ⟨j'.castSucc, α⟩).jet word z) ≤ Kb)
    (hbackground : ∀ i sign (j : Fin m) (z : ℂ),
      z ∈ ((T.test i).geometry.room sign j).domain → ∀ l word, word ∈ R.derivatives →
        logPlusNorm (((Ev i).background sign j l).jet word z) ≤ Kb)
    (hnormalization : ∀ i sign (r : NormalizationRequest m) (hr : r ∈ R.normalizations)
      (z : ℂ) (s : ℝ), 0 ≤ s →
      z ∈ ((T.test i).geometry.room sign r.band).domain →
      (∀ l, r.band ≤ l →
        |(((T.test i).geometry.determination sign r.band).scale l z).re| +
          logPlusNorm (((T.test i).geometry.determination sign r.band).scale l z) ≤ s) →
      ∀ word ∈ R.derivatives,
        logPlusNorm ((D.normalization i sign r hr).jet word z) ≤ Kn * s + Kn) :
    NumericalChartFrameScaleDomination T D := by
  let kappa : ℝ := 1 + Kr + Kb + Kn
  have hkappa : 1 ≤ kappa := by dsimp only [kappa]; linarith
  have hkappa0 : 0 ≤ kappa := zero_le_one.trans hkappa
  have hKrle : Kr ≤ kappa := by dsimp only [kappa]; linarith
  have hKble : Kb ≤ kappa := by dsimp only [kappa]; linarith
  have hKnle : Kn ≤ kappa := by dsimp only [kappa]; linarith
  unfold NumericalChartFrameScaleDomination
  refine ⟨kappa, kappa, hkappa0, hkappa0, ?_, ?_⟩
  · intro i sign j z V hz hready hscale _henter
    have hV : 0 ≤ V :=
      retainedRoom_budget_nonneg (hscale sign j j le_rfl hz)
    unfold NumericalLossFactorsAt
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign' α hα word hword hloss
      have hd : z ∈ (Ev i).domain sign' α := by
        unfold PacketEvaluation.lossDomain at hloss
        split_ifs at hloss
        exacts [hloss.2, hloss]
      obtain ⟨roomSign, rj, hrj, hroom⟩ := hdom i sign' α z hd
      exact (hraw sign' α hα.requestedMainLabel i roomSign rj z V hV hrj hroom hready hd
        (fun l hl => hscale roomSign rj l hl hroom) word hword).trans
        (retainedRoom_affine_le hKrle hV)
    · intro sign' j' α l hlab word hword _ hzd
      exact (hbackgroundRaw i sign j z hz sign' j' α l hlab word hword hzd).trans
        (retainedRoom_const_le hkappa0 hKble hV)
    · intro l word hword
      exact (hbackground i sign j z hz l word hword).trans
        (retainedRoom_const_le hkappa0 hKble hV)
    · intro r hr hband word hword
      have hroom : z ∈ ((T.test i).geometry.room sign r.band).domain := by
        rw [hband]
        exact hz
      exact (hnormalization i sign r hr z V hV hroom
        (fun l hl => hscale sign r.band l hl hroom) word hword).trans
        (retainedRoom_affine_le hKnle hV)
  · intro i j₀ z V hready hscale _henter
    have hVroom (sign : Bool) (l : Fin m) (hl : j₀ < l)
        (hz : z ∈ ((T.test i).geometry.room sign l).domain) : 0 ≤ V :=
      retainedRoom_budget_nonneg (hscale sign l l hl le_rfl hz)
    unfold JoinFactorsBoundedAt
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign l α hl hα word hword hz hd
      have hV := hVroom sign l hl hz
      exact (hraw sign ⟨l.castSucc, α⟩ hα.requestedMainLabel i sign l z V hV le_rfl hz hready hd
        (fun l' hl' => hscale sign l l' hl hl' hz) word hword).trans
        (retainedRoom_affine_le hKrle hV)
    · intro sign l α l' hl hlab word hword hz _ hd
      exact (hbackgroundRaw i sign l z hz sign l α l' hlab word hword hd).trans
        (retainedRoom_const_le hkappa0 hKble (hVroom sign l hl hz))
    · intro sign l l' hl word hword hz
      exact (hbackground i sign l z hz l' word hword).trans
        (retainedRoom_const_le hkappa0 hKble (hVroom sign l hl hz))
    · intro sign l l' hl hll hz
      exact (hscale sign l l' hl hll hz).trans
        (retainedRoom_budget_le hkappa (hVroom sign l hl hz))

end Hilbert16.OneRateLayers
