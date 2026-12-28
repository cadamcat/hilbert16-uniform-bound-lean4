import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CleanedTransitionIdentity
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.Separation.CollarDefects
/-! # Fixed-gap decay of actual positive weighted children -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.PacketCalculus.SourceAlgebra
  Hilbert16.ExponentialMonomial Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R L : PacketRequest m n k b}

/-- At order zero the actual weighted child is the original child value
times the exponential of the current determination's owning scale. -/
theorem weightedRawChildJet_nil {T : PacketTest F n b R} (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) :
    weightedRawChildJet E sign j α a [] z =
      Complex.exp (-(a : ℂ) * (T.geometry.determination sign j).scale j z) *
        (E.raw sign (PacketLabel.child j α a)).jet [] z := by
  simp [weightedRawChildJet, wordSplits, transitionWeightJet, expJetForm,
    E.logarithm_identity sign j j z hz, BandDetermination.scale]

/-- A fixed margin of child growth spends the same margin from the exact
extracted exponential, leaving its original exponent visible. -/
theorem weightedRawChildJet_nil_bound {T : PacketTest F n b R} (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (a η K : ℝ) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (hchild : logPlusNorm ((E.raw sign (PacketLabel.child j α a)).jet [] z) ≤
      η * ((T.geometry.determination sign j).scale j z).re + K) :
    ‖weightedRawChildJet E sign j α a [] z‖ ≤
      Real.exp K * Real.exp (-(a - η) * ((T.geometry.determination sign j).scale j z).re) := by
  rw [weightedRawChildJet_nil E sign j α a hz, norm_mul, Complex.norm_exp]
  have hre : (-(a : ℂ) * (T.geometry.determination sign j).scale j z).re =
      -a * ((T.geometry.determination sign j).scale j z).re := by simp
  rw [hre]
  calc
    _ ≤ Real.exp (-a * ((T.geometry.determination sign j).scale j z).re) *
        Real.exp (η * ((T.geometry.determination sign j).scale j z).re + K) :=
      mul_le_mul_of_nonneg_left
        (Hilbert16.Separation.norm_le_exp_of_logPlusNorm_le hchild) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- Every requested actual positive child pays one fixed support gap on
the preceding fringe. The growth coefficient and its side demand remain
explicit; the threshold retains the family's original expressions.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–158,288–313. -/
theorem positive_raw_child_value_bounds {ι : Type}
    {tests : ControlledPacketTests F b R ι} {E : ∀ p, PacketEvaluation C (tests.test p)}
    (B : UniformPacketBounds tests E) (K : ℝ) (hK : 0 ≤ K)
    (growth : PacketLabelGrowth tests E L K) (hword : [] ∈ L.derivatives)
    (c : ℝ) (hc : 0 < c)
    (hside : 2 * (K + 1) / (c / 2) ≤ R.minimumSideWeight) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ tests.threshold.comparisons, e.1 = t.1) ∧
      ∀ p sign (j : Fin m) (hj : j.val + 1 < m) (α : Space j.val) (a : ℝ),
        (sign, PacketLabel.child j α a) ∈ L.labels → c ≤ a → ∀ z,
        z ∈ ((tests.test p).geometry.room sign j).fringe →
        (tests.test p).InWindow H z.re →
        ‖weightedRawChildJet (E p) sign j α a [] z‖ ≤
          Real.exp K * Real.exp (-(c / 2) *
            (((tests.test p).geometry.determination sign j).scale j z).re) := by
  obtain ⟨Hg, hHg, hGrowth⟩ := growth
  obtain ⟨Hp, hHp, hphase⟩ := next_phase_growth_at_margin B K hK (c / 2)
    (div_pos hc (by norm_num)) hside
  let H : RateThreshold m :=
    ⟨B.threshold.comparisons ++ (Hg.comparisons ++ Hp.comparisons)⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact B.threshold_expressions e he
    · rcases List.mem_append.mp he with he | he
      · exact hHg e he
      · exact hHp e he
  · rintro p sign j hj α a hlabel hgap z hz ⟨after,hready⟩
    have hb : B.threshold.Ready (tests.test p).path z.re :=
      fun e he => hready e (List.mem_append_left _ he)
    have hg : Hg.Ready (tests.test p).path z.re :=
      fun e he => hready e (List.mem_append_right _ (List.mem_append_left _ he))
    have hp : Hp.Ready (tests.test p).path z.re :=
      fun e he => hready e (List.mem_append_right _ (List.mem_append_right _ he))
    have hnext := (fringe_subset_next_belowSide (tests.test p).geometry hj hz).1
    have hchild := hGrowth.raw_growth p sign ⟨j.val + 1, hj⟩ (Fin.snoc α a)
      [] hword z ⟨⟨hnext,after,hg⟩,Or.inl ⟨_,_,rfl,hlabel,hnext⟩⟩
    have hsmall := hphase p sign j hj z hz hb hp
      (((E p).raw sign (PacketLabel.child j α a)).jet [] z) hchild
    apply (weightedRawChildJet_nil_bound (E p) sign j α a (c / 2) K hz.1 hsmall).trans
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg K)
    apply Real.exp_le_exp.mpr
    have hS := ((tests.test p).geometry.scale_re_positive le_rfl hz.1).le
    nlinarith

end Hilbert16.AnalyticOperations
