import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Sharp.Core
import Hilbert16.OrdinaryPacketPackages.Sharp.DifferentiatedData
import Hilbert16.OrdinaryPacketPackages.Sharp.Logistic
import Hilbert16.OrdinaryPacketPackages.Sharp.Uniform
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {t₀ : Tag} {e : Fin (n + k)}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)}

/-- A logarithm of a norm is at most the logarithm of `max 1 B` once the norm
is at most `B`. -/
private theorem logPlusNorm_le_log_max {z : ℂ} {B : ℝ} (hB : ‖z‖ ≤ B) :
    logPlusNorm z ≤ Real.log (max 1 B) := by
  unfold logPlusNorm
  refine Real.log_le_log ?_ ?_
  · exact lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖z‖)
  · exact max_le (le_max_left 1 B) (hB.trans (le_max_right 1 B))

/-- Logarithm of one bound for every requested jet of the global logistic cutoff.
Source: 04-calculus.tex:407–452. -/
private def sharpSourceLossShift (e : Fin (n + k)) (R : PacketRequest m n k b) : ℝ :=
  Real.log (max 1 (sigmoidJetBound e R.derivatives))

private theorem sharpSourceLossShift_nonneg (e : Fin (n + k)) (R : PacketRequest m n k b) :
    0 ≤ sharpSourceLossShift e R := by
  unfold sharpSourceLossShift
  exact Real.log_nonneg (le_max_left 1 (sigmoidJetBound e R.derivatives))

private theorem logPlusNorm_sigmoidCutoff_jet_le
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (x : ComplexSpace (n + k)) :
    logPlusNorm (complexIndependentJet word (sigmoidCutoff e) x) ≤
      sharpSourceLossShift e R := by
  unfold sharpSourceLossShift
  exact logPlusNorm_le_log_max (norm_sigmoid_jet_le e hw x)

/-- Enlarging the additive constant by the nonnegative logistic shift preserves
an upper bound. -/
private theorem source_loss_add_shift {X A K : ℝ}
    (h : X ≤ A + (K - sharpSourceLossShift e R)) : X ≤ A + K := by
  linarith [sharpSourceLossShift_nonneg e R]

private theorem unsharpIndex_member {U : UniformPacketBounds A E}
    (s : PacketSourceIndex (sharpUniformBounds (t₀ := t₀) (e := e) U)) :
    (unsharpIndex s).member = s.member := rfl

private theorem sharpEvaluation_cutoff_jet
    {T : PacketTest F n b R} (Ev : PacketEvaluation C T)
    (c : (sharpCore C t₀ e).Cutoff) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((sharpEvaluation (t₀ := t₀) (e := e) Ev).cutoff c).jet word z =
      complexIndependentJet word (sigmoidCutoff e) (T.input z) := rfl

private theorem JoinFactorsBoundedAt_sharp (i : ι) (j : Fin m) (z : ℂ) (V : ℝ) :
    JoinFactorsBoundedAt A (fun t => sharpEvaluation (t₀ := t₀) (e := e) (E t)) i j z V ↔
      JoinFactorsBoundedAt A E i j z V := Iff.rfl

/-- Move one numerical loss level from the old core to the sharp core.
The additive constant grows by the logistic jet shift; every source is read
back through `unsharpIndex`. Source: 04-calculus.tex:407–452. -/
private theorem sharpNumericalSourceLossBounds (DB : DifferentiatedPacketBounds A E)
    {epsilon K : ℝ} {H : RateThreshold m} (hε : 0 < epsilon)
    (hKnn : 0 ≤ K - sharpSourceLossShift e R)
    (B : NumericalSourceLossBounds A E DB.toUniformPacketBounds DB.fixedSourceLossData
      epsilon (K - sharpSourceLossShift e R) H) :
    NumericalSourceLossBounds A (fun i => sharpEvaluation (t₀ := t₀) (e := e) (E i))
      (sharpUniformBounds DB.toUniformPacketBounds) (sharpFixedSourceLossData DB)
      epsilon K H where
  cost_large := fun s z hz hready =>
    B.cost_large (unsharpIndex s) z (unsharpIndex_active s ▸ hz) hready
  cutoff_raw_loss := fun s hjoin sign α word hw z hz hready hdem hdom =>
    source_loss_add_shift (B.cutoff_raw_loss (unsharpIndex s)
      ((unsharpIndex_joinIndex s).symm.trans hjoin) sign α word hw z
      (unsharpIndex_active s ▸ hz) hready hdem hdom)
  cutoff_background_raw_loss := fun s hjoin sign j α l hl word hw z hz hready hdem hdom =>
    source_loss_add_shift (B.cutoff_background_raw_loss (unsharpIndex s)
      ((unsharpIndex_joinIndex s).symm.trans hjoin) sign j α l hl word hw z
      (unsharpIndex_active s ▸ hz) hready hdem hdom)
  cutoff_background_loss := fun s hjoin l word hw z hz hready =>
    source_loss_add_shift (B.cutoff_background_loss (unsharpIndex s)
      ((unsharpIndex_joinIndex s).symm.trans hjoin) l word hw z (unsharpIndex_active s ▸ hz) hready)
  cutoff_rule_loss := fun s _c _r _hr _hd _hl _cos _hc _hmech word hw z hz _hready => by
    have hpos : 0 < s.term.cost z := s.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2
    have hOldRhs : 0 ≤ epsilon * s.term.cost z + (K - sharpSourceLossShift e R) :=
      add_nonneg (mul_nonneg hε.le hpos.le) hKnn
    rw [sharpEvaluation_cutoff_jet]
    exact (logPlusNorm_sigmoidCutoff_jet_le word hw ((A.test s.member).input z)).trans
      (by linarith [hOldRhs])
  cutoff_normalization_loss := fun s hjoin r hr hband word hw z hz hready =>
    source_loss_add_shift (B.cutoff_normalization_loss (unsharpIndex s)
      ((unsharpIndex_joinIndex s).symm.trans hjoin) r hr hband word hw z (unsharpIndex_active s ▸ hz) hready)
  cutoff_scale_loss := fun s hjoin sign j l hjl z hz hready hroom =>
    source_loss_add_shift (B.cutoff_scale_loss (unsharpIndex s)
      ((unsharpIndex_joinIndex s).symm.trans hjoin) sign j l hjl z (unsharpIndex_active s ▸ hz) hready hroom)
  join_normalization_loss := fun s j hjoin r hr hband word hw z hz hready hcol =>
    source_loss_add_shift (B.join_normalization_loss (unsharpIndex s) j
      ((unsharpIndex_joinIndex s).symm.trans hjoin) r hr hband word hw z (unsharpIndex_active s ▸ hz) hready hcol)
  later_join_normalization_loss := fun s j hjoin r hr hlt word hw z hz hready hdom =>
    source_loss_add_shift (B.later_join_normalization_loss (unsharpIndex s) j
      ((unsharpIndex_joinIndex s).symm.trans hjoin) r hr hlt word hw z (unsharpIndex_active s ▸ hz) hready hdom)
  join_factor_loss := fun s j hjoin z hz hready => by
    refine (JoinFactorsBoundedAt_sharp s.member j z _).mpr
      ((B.join_factor_loss (unsharpIndex s) j
        ((unsharpIndex_joinIndex s).symm.trans hjoin) z (unsharpIndex_active s ▸ hz) hready).mono ?_)
    rw [unsharpIndex_member]
    linarith [sharpSourceLossShift_nonneg e R]

/-- Numerical losses on the sharp core, with the same fixed source data.
Source: 04-calculus.tex:407–452. -/
/- Proof sketch. For each epsilon take the old K0/H0 and add the nonnegative
logarithm of max 1 (sigmoidJetBound e R.derivatives) to K0.
For every later K/H use the old certificate at K minus that logarithm.
Transport all ten fields along unsharpIndex, including cost_large; use the
finite sigmoid jet bound for cutoff_rule_loss and the old nonnegative RHS. -/
theorem sharpSourceLossEvent (DB : DifferentiatedPacketBounds A E) :
    FixedSourceLossEvent A (fun i => sharpEvaluation (t₀ := t₀) (e := e) (E i))
      (sharpUniformBounds DB.toUniformPacketBounds) (sharpFixedSourceLossData DB) := by
  intro epsilon hε
  obtain ⟨K₀, H₀, hallowed, htail⟩ := DB.sourceLossEvent epsilon hε
  refine ⟨K₀ + sharpSourceLossShift e R, H₀, hallowed, ?_⟩
  intro K H hK hH
  have hle : K₀ ≤ K - sharpSourceLossShift e R := by linarith
  obtain ⟨hKnn, hbounds⟩ := htail (K - sharpSourceLossShift e R) H hle hH
  refine ⟨by linarith [sharpSourceLossShift_nonneg e R], ?_⟩
  intro hcmp
  exact sharpNumericalSourceLossBounds DB hε hKnn (hbounds hcmp)

end Hilbert16.OrdinaryPacketPackages
