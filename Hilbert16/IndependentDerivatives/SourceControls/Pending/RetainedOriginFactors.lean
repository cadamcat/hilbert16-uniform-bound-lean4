import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.SymbolSourceOrigins
import Hilbert16.OwningSymbols.Tails
/-! # Relative factors of retained symbol origins

Source: 03-separation.tex:174–204; 04-calculus.tex:407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected source keeps the join index of its original.
Source: 03-separation.tex:174–205 and 04-calculus.tex:417–429. -/
private theorem retainedJoinIndex {C : PacketCore Tag F n b} {i j : Fin m}
    {x : SourceMechanism C i} {y : SourceMechanism C j}
    (h : j = i) (e : HEq x y) : y.joinIndex = x.joinIndex := by
  subst j
  rw [eq_of_heq e]

/-- The reserve is at least one half. Its square is at least the old
reserve, so the precision change preserves each join comparison.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–452. -/
theorem retainedOrigins_half_factors {S : PacketRequest m n k b}
    {V : PacketAtlas Tag F n b} {C : PacketCore Tag F n b}
    {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
    {E : ∀ a, PacketEvaluation C (A.test a)} {L : ∀ a, TailEvalOn S V (E a)}
    (B : DifferentiatedPacketBounds A E) (TB : TailLabelBoundsOn S V A E B L)
    (h : TailLabelBoundsRetainedOrigins B TB) :
    TailSourceFactorOutput B TB (1 / 2 : ℝ) := by
  obtain ⟨r, common, hr, origins⟩ := h
  have h_res : (1 / 2 : ℝ) ≤ r := by linarith [B.joinReserve_positive]
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [common]
    exact mul_le_mul_of_nonneg_right h_res B.sourcePrecision_positive.le
  · refine ⟨r, by linarith [B.joinReserve_lt_one], by linarith [B.joinReserve_lt_one], ?_⟩
    intro i sign j α ha word hw direction q p join
    obtain ⟨s, hm, hs, hb, mech, _, prec, lower, active⟩ :=
      origins i sign j α ha word hw direction q
    refine ⟨s, (retainedJoinIndex hb mech).trans join, hm, hs, hb,
      fun z hz => active z
        ((A.test i).ownerRegion_onTail_subset (L i).room sign j .band hz.1.1.1).1 hz.1.1.2.2 hz.2, ?_⟩
    rw [prec, lower]
    have square : B.joinReserve ≤ r * r := by
      rw [hr]
      nlinarith [sq_nonneg ((1 - B.joinReserve) / 2)]
    exact (mul_le_mul_of_nonneg_right square
      (mul_nonneg s.term.precision_positive.le s.term.costLower_positive.le)).trans_eq (by ring)
  · intro i sign j α ha word hw direction q
    obtain ⟨s, hs_mem, hs_sign, hs_band, hs_mech, hs_cost, hs_prec, hs_costLower, hs_active⟩ :=
      origins i sign j α ha word hw direction q
    refine ⟨s, hs_mem, hs_sign, hs_band, hs_mech, hs_cost, ?_, ?_,
      fun z hz => hs_active z
        ((A.test i).ownerRegion_onTail_subset (L i).room sign j .band hz.1.1.1).1 hz.1.1.2.2 hz.2⟩
    · rw [hs_prec]
      nlinarith [s.term.precision_positive]
    · rw [hs_costLower]
      linarith [s.term.costLower_positive]

end Hilbert16.IndependentDerivatives
