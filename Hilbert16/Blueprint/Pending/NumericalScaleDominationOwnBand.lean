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
/-! # Scalar chart control from bounds in the requested bands -/

noncomputable section

namespace Hilbert16.Blueprint

private lemma numericalOwnBand_logPlusNorm_nonneg (z : ℂ) : 0 ≤ logPlusNorm z := by
  unfold logPlusNorm
  exact Real.log_nonneg (le_max_left 1 ‖z‖)

private lemma numericalOwnBand_bound_eq {K V : ℝ} : K * (V + 1) = K * V + K := by
  rw [mul_add, mul_one]

private lemma numericalOwnBand_le_target {K X : ℝ} (hK : 1 ≤ K) (hX : 0 ≤ X) :
    X ≤ K * X + K := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hmul : X ≤ K * X := by
    have h := mul_le_mul_of_nonneg_left hK hX
    rw [mul_one, mul_comm X K] at h
    exact h
  have hsum := add_le_add hmul hK0
  rw [add_zero] at hsum
  exact hsum

private lemma numericalOwnBand_const_le_target {K V : ℝ} (hK : 1 ≤ K) (hV : 0 ≤ V) :
    K ≤ K * V + K := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have h1 : (1 : ℝ) ≤ V + 1 := le_add_of_nonneg_left hV
  have h := mul_le_mul_of_nonneg_left h1 hK0
  rw [mul_one] at h
  exact h.trans (le_of_eq numericalOwnBand_bound_eq)

/- Choose kappa = K and c0 = K before every scalar budget V. For a cutoff
point, its current scale forces V >= 0. Treat a terminal raw with hterminal;
for a nonterminal raw, lossDomain supplies its own room, and hraw applies
with t = V. Background and normalization bounds then give K * (V + 1).
For each join factor, its own containing room forces V >= 0 from the
later-scale hypothesis. Apply the same raw/background estimates there;
the scale clause follows from K >= 1. Keep all domains, requested labels
and words. No sign of an external source cost is assumed. -/
/-- Uniform bounds in the requested bands give scalar cutoff and later-join
control with one affine coefficient fixed before the scalar budget.
Source: 03-separation.tex:174–204; 04-calculus.tex:291–312,407–429. -/
theorem numericalChartFrameScaleDomination_of_ownBandBounds {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    {Ev : ∀ i, PacketEvaluation C (T.test i)} (Db : DifferentiatedPacketBounds T Ev)
    (K : ℝ) (hK : 1 ≤ K)
    (hrawRooms : ∀ i sign (j : Fin m) (α : Space j.val),
      (Ev i).domain sign ⟨j.castSucc, α⟩ ⊆ ((T.test i).geometry.room sign j).domain)
    (hraw : ∀ i sign (j : Fin m) (α : Space j.val),
      R.RequestedMainLabel sign ⟨j.castSucc, α⟩ → ∀ w ∈ R.derivatives, ∀ z : ℂ,
      z ∈ ((T.test i).geometry.room sign j).domain → z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
      Db.threshold.Ready (T.test i).path z.re → ∀ t : ℝ, 0 ≤ t →
      (∀ l : Fin m, j ≤ l →
        |(((T.test i).geometry.determination sign j).scale l z).re| +
          logPlusNorm (((T.test i).geometry.determination sign j).scale l z) ≤ t) →
      logPlusNorm (((Ev i).raw sign ⟨j.castSucc, α⟩).jet w z) ≤ K * (t + 1))
    (hterminal : ∀ i sign₀ (j₀ : Fin m) (z : ℂ),
      z ∈ ((T.test i).geometry.room sign₀ j₀).domain →
      ∀ sign (ν : Space m), R.RequestedMainLabel sign (PacketLabel.leaf m ν) →
      ∀ w ∈ R.derivatives,
      z ∈ (Ev i).domain sign (PacketLabel.leaf m ν) →
      logPlusNorm (((Ev i).raw sign (PacketLabel.leaf m ν)).jet w z) ≤ K)
    (hbackgroundRaw : ∀ i sign₀ (j₀ : Fin m) (z : ℂ),
      z ∈ ((T.test i).geometry.room sign₀ j₀).domain →
      ∀ sign (j : Fin m) (α : Space j.val) l,
      RequestedBackgroundLabel R sign j α l → ∀ w ∈ R.derivatives,
      z ∈ (Ev i).backgroundRawDomain l sign ⟨j.castSucc, α⟩ →
      logPlusNorm (((Ev i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z) ≤ K)
    (hbackground : ∀ i sign (j : Fin m) (z : ℂ),
      z ∈ ((T.test i).geometry.room sign j).domain → ∀ l w, w ∈ R.derivatives →
      logPlusNorm (((Ev i).background sign j l).jet w z) ≤ K)
    (hnormalization : ∀ i sign (r : NormalizationRequest m) (hr : r ∈ R.normalizations) (z : ℂ),
      z ∈ ((T.test i).geometry.room sign r.band).domain →
      Db.threshold.Ready (T.test i).path z.re → ∀ t : ℝ, 0 ≤ t →
      (∀ l : Fin m, r.band ≤ l →
        |(((T.test i).geometry.determination sign r.band).scale l z).re| +
          logPlusNorm (((T.test i).geometry.determination sign r.band).scale l z) ≤ t) →
      ∀ w ∈ R.derivatives,
        logPlusNorm ((Db.normalization i sign r hr).jet w z) ≤ K * (t + 1)) :
    NumericalChartFrameScaleDomination T Db := by
  unfold NumericalChartFrameScaleDomination
  refine ⟨K, ⟨K, ⟨zero_le_one.trans hK, ⟨zero_le_one.trans hK, ⟨?_, ?_⟩⟩⟩⟩⟩
  · intro i sign j z V hz hready hscale _hentry
    have hV0 : 0 ≤ V :=
      le_trans (add_nonneg (abs_nonneg _) (numericalOwnBand_logPlusNorm_nonneg _))
        (hscale sign j j le_rfl hz)
    unfold NumericalLossFactorsAt
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sg' α hlab word hw hzd
      rcases α with ⟨jj, a⟩
      induction jj using Fin.lastCases with
      | last =>
        exact (hterminal i sign j z hz sg' a hlab.requestedMainLabel word hw
          (PacketEvaluation.mem_domain_of_mem_lossDomain (Nat.lt_irrefl m) hzd)).trans
          (numericalOwnBand_const_le_target (K := K) (V := V) hK hV0)
      | cast j' =>
        have hzr : z ∈ ((T.test i).geometry.room sg' j').domain :=
          PacketEvaluation.mem_room_of_mem_lossDomain (α := ⟨j'.castSucc, a⟩) (by simp) hzd
        exact (hraw i sg' j' a hlab.requestedMainLabel word hw z hzr
          (by rw [PacketEvaluation.lossDomain_castSucc] at hzd; exact hzd.2) hready V
          hV0 (fun l hl => hscale sg' j' l hl hzr)).trans
          (le_of_eq (numericalOwnBand_bound_eq (K := K) (V := V)))
    · intro sg' j' α l hreq word hw _ hzd
      exact (hbackgroundRaw i sign j z hz sg' j' α l hreq word hw hzd).trans
        (numericalOwnBand_const_le_target (K := K) (V := V) hK hV0)
    · intro l word hw
      exact (hbackground i sign j z hz l word hw).trans
        (numericalOwnBand_const_le_target (K := K) (V := V) hK hV0)
    · intro r hr hrb word hw
      have hzb : z ∈ ((T.test i).geometry.room sign r.band).domain := by
        rw [hrb]
        exact hz
      exact (hnormalization i sign r hr z hzb hready V hV0
        (fun l hl => hscale sign r.band l hl hzb) word hw).trans
        (le_of_eq (numericalOwnBand_bound_eq (K := K) (V := V)))
  · intro i j₀ z V hready hJscale _hJentry
    have hV0of : ∀ sg (l : Fin m), j₀ < l →
        z ∈ ((T.test i).geometry.room sg l).domain → 0 ≤ V := fun sg l hjl hzl =>
      le_trans (add_nonneg (abs_nonneg _) (numericalOwnBand_logPlusNorm_nonneg _))
        (hJscale sg l l hjl le_rfl hzl)
    unfold JoinFactorsBoundedAt
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sg l α hjl hlab word hw hzl hzd
      have hV0 := hV0of sg l hjl hzl
      exact (hraw i sg l α hlab.requestedMainLabel word hw z hzl hzd hready V hV0
        (fun l' hl' => hJscale sg l l' hjl hl' hzl)).trans
        (le_of_eq (numericalOwnBand_bound_eq (K := K) (V := V)))
    · intro sg l α l' hjl hreq word hw hzl _ hzd
      exact (hbackgroundRaw i sg l z hzl sg l α l' hreq word hw hzd).trans
        (numericalOwnBand_const_le_target (K := K) (V := V) hK (hV0of sg l hjl hzl))
    · intro sg l l' hjl word hw hzl
      exact (hbackground i sg l z hzl l' word hw).trans
        (numericalOwnBand_const_le_target (K := K) (V := V) hK (hV0of sg l hjl hzl))
    · intro sg l l' hjl hll' hzl
      exact (hJscale sg l l' hjl hll' hzl).trans
        (numericalOwnBand_le_target (K := K) (X := V) hK (hV0of sg l hjl hzl))

end Hilbert16.Blueprint
