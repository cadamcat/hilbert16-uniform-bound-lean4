import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.BandComparisons
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CollarDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CutoffFringe
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.SecondaryCosine
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins.Identities4
/-!
# Exponential precision of later rates across a retained join

The triangular rate multiplier costs a fixed exponential of a later
reference logarithm. Half the original background join precision absorbs it.
Source: 03-separation.tex:289–294,379–411,1104–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins
open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

theorem exists_later_scale_join_errors (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (hj : j.val + 1 < m) (r : Fin m) z,
        j < r → z ∈ ((A.test i).geometry.room sign j).collar →
        far.threshold.Ready (A.test i).path z.re →
        ‖((A.test i).geometry.determination sign j).scale r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, hj⟩).scale r z‖ ≤
          G.bounds.constant * Real.exp (-(G.bounds.joinPrecision / 2) *
            (A.test i).path.joinCost j z.re) := by
  obtain ⟨D, hD, hmult⟩ := exists_band_difference_multiplier F
  obtain ⟨base, hbase, herror⟩ := exists_coupled_threshold_error_and_height Q.far zero_lt_one
  have hc : 0 < G.bounds.joinPrecision / (4 * D) :=
    div_pos G.bounds.joinPrecision_positive (mul_pos (by norm_num) hD)
  obtain ⟨cost, _, hcost⟩ := exists_joinCost_reference_threshold G Q hc
  let far := enlargeCoupledFarThreshold (combineCoupledFarThreshold base cost) 1
  refine ⟨far, fun i u hr => hbase i u
    (combineCoupledFarThreshold_ready (raiseComparisonThreshold_ready_base hr)).1, ?_⟩
  intro i sign j hj r z hjr hz hr
  let T := A.test i
  let next : Fin m := ⟨j.val + 1, hj⟩
  have hparts := combineCoupledFarThreshold_ready (raiseComparisonThreshold_ready_base hr)
  have hs : T.geometry.commonStart < z.re := T.geometry.commonStart_lt_of_mem_room hz.1
  have horder := referenceLog_antitone_of_enlarged_ready
    (combineCoupledFarThreshold base cost) zero_le_one hr
  have herr := (herror i z.re hparts.1 hs).1
  have hnext : z ∈ (T.geometry.room sign next).domain := (collar_inward_next T.geometry hj hz).1
  have hbackground (l : Fin m) (_ : r ≤ l) :
      ‖(T.geometry.determination sign j).background z l -
        (T.geometry.determination sign next).background z l‖ ≤
      G.bounds.constant * Real.exp (-G.bounds.joinPrecision * T.path.joinCost j z.re) := by
    have h := G.bounds.background_join i sign j hj l z hz (far.packet_ready i z.re hr)
    rw [(E i).background_identity sign j l z hz.1,
      (E i).background_identity sign next l z hnext] at h
    exact h
  have hnextr : next ≤ r := by change j.val + 1 ≤ r.val; exact Nat.succ_le_of_lt hjr
  obtain ⟨_, hscale⟩ := hmult T.path T.geometry sign sign j next next r r z
    (G.bounds.constant * Real.exp (-G.bounds.joinPrecision * T.path.joinCost j z.re))
    hz.1 hnext (by change j.val ≤ j.val + 1; omega) le_rfl
    (by change j.val + 1 ≤ r.val + 1; have := hnextr; change j.val + 1 ≤ r.val at this; omega)
    le_rfl horder herr (mul_nonneg G.bounds.constant_positive.le (Real.exp_pos _).le) hbackground
  have hcostj := hcost i j z.re hparts.2 hs
  have hlog : T.path.referenceLog j z.re ≤ 2 * Real.exp (T.path.referenceLog j z.re / 2) := by
    linarith [Real.add_one_le_exp (T.path.referenceLog j z.re / 2)]
  have habsorb : D * T.path.referenceLog next z.re ≤
      G.bounds.joinPrecision / 2 * T.path.joinCost j z.re := by
    have hle := horder (show j ≤ next from Nat.le_succ _)
    calc
      _ ≤ D * T.path.referenceLog j z.re := mul_le_mul_of_nonneg_left hle hD.le
      _ ≤ D * (2 * Real.exp (T.path.referenceLog j z.re / 2)) :=
        mul_le_mul_of_nonneg_left hlog hD.le
      _ ≤ D * (2 * ((G.bounds.joinPrecision / (4 * D)) * T.path.joinCost j z.re)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcostj (by norm_num)) hD.le
      _ = _ := by field_simp; ring
  calc
    _ ≤ Real.exp (D * T.path.referenceLog next z.re) *
        (G.bounds.constant * Real.exp (-G.bounds.joinPrecision * T.path.joinCost j z.re)) :=
      hscale hnextr
    _ = G.bounds.constant * Real.exp (D * T.path.referenceLog next z.re -
        G.bounds.joinPrecision * T.path.joinCost j z.re) := by rw [sub_eq_add_neg, Real.exp_add, neg_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) G.bounds.constant_positive.le

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins
