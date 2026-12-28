import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffFringe
import Hilbert16.PackageProofs.SourceEnvelope.Top.JoinEnvelope
import Hilbert16.PackageProofs.SourceEnvelope.Top.SecondaryCosine
import Hilbert16.PackageProofs.SourceRatios.BandComparisons
import Hilbert16.PackageProofs.SourceRatios.ScalarThresholds
/-!
# Adjacent join comparison estimates

Source: 03-separation.tex:379–411,617–630,776–790.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Adjacent actual logarithms and scales retain their common exponential
join error, up to one fixed exponential multiplier in the retained logarithm. -/
theorem exists_adjacent_band_join_estimate (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (D : ℝ), 0 < D ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (hj : j < p) (r : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).collar → p.val ≤ r.val + 1 →
        far.threshold.Ready (A.test i).path z.re →
        ‖((A.test i).geometry.determination sign j).logarithm r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm r z‖ ≤
            G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
              G.bounds.joinPrecision * (A.test i).path.joinCost j z.re) ∧
        (p ≤ r → ‖((A.test i).geometry.determination sign j).scale r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).scale r z‖ ≤
            G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
              G.bounds.joinPrecision * (A.test i).path.joinCost j z.re)) := by
  obtain ⟨D, hD, hmultiplier⟩ := exists_band_difference_multiplier F
  obtain ⟨base, hbase, herror⟩ := exists_coupled_threshold_error_and_height Q.far zero_lt_one
  let far := enlargeCoupledFarThreshold base 1
  refine ⟨far, D, hD, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i sign j hj r z hz hpr hready
  have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
  let next : Fin m := ⟨j.val + 1, hjnext⟩
  have hnext : 0 < next.val := by dsimp only [next]; omega
  have hprev : (⟨next.val - 1, by omega⟩ : Fin m) = j := by
    apply Fin.ext
    dsimp only [next]
    omega
  have hz' : z ∈ ((A.test i).geometry.room sign next).domain := by
    apply (A.test i).geometry.entering_overlap sign next hnext
    simpa only [hprev] using hz
  have hnextp : next ≤ p := by
    change j.val + 1 ≤ p.val
    exact Nat.succ_le_of_lt hj
  have hbackground (l : Fin m) (_hrl : r ≤ l) :
      ‖((A.test i).geometry.determination sign j).background z l -
        ((A.test i).geometry.determination sign next).background z l‖ ≤
      G.bounds.constant * Real.exp (-G.bounds.joinPrecision * (A.test i).path.joinCost j z.re) := by
    have h := G.bounds.background_join i sign j hjnext l z hz (far.packet_ready i z.re hready)
    rw [(E i).background_identity sign j l z hz.1,
      (E i).background_identity sign next l z hz'] at h
    exact h
  obtain ⟨hlog, hscale⟩ := hmultiplier (A.test i).path (A.test i).geometry sign sign j next p r r z
    (G.bounds.constant * Real.exp (-G.bounds.joinPrecision * (A.test i).path.joinCost j z.re))
    hz.1 hz' hj.le hnextp hpr le_rfl
    (referenceLog_antitone_of_enlarged_ready base zero_le_one hready)
    (herror i z.re (raiseComparisonThreshold_ready_base hready)
      ((A.test i).geometry.commonStart_lt_of_mem_room hz.1)).1
    (mul_nonneg G.bounds.constant_positive.le (Real.exp_pos _).le) hbackground
  have heq : Real.exp (D * (A.test i).path.referenceLog p z.re) *
      (G.bounds.constant * Real.exp (-G.bounds.joinPrecision * (A.test i).path.joinCost j z.re)) =
      G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
        G.bounds.joinPrecision * (A.test i).path.joinCost j z.re) := by
    rw [sub_eq_add_neg, Real.exp_add, neg_mul]
    ring
  exact ⟨hlog.trans_eq heq, fun h => (hscale h).trans_eq heq⟩

end Hilbert16.PackageProofs.SourceRatios
