import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.Tails
/-! # Source factors under normalization along a prefix

Source: 03-separation.tex:62–76,174–204,238–253; 04-calculus.tex:245–268.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected precision, reserve and active points of each normal
source come from the same raw source on the prefix path.
Source: 03-separation.tex:174–205,238–253 and 04-calculus.tex:245–268,407–429. -/
theorem normalTailBoundsOf_factor_output {C : PacketCore Tag F n b} {D : PacketData C}
    {p : Fin m} {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π g) {R : PacketRequest m n k b}
    (hR : PrefixTailRequest p π R) {W : PacketRequest m n k b}
    (hW : (T.demand R hR).Refines W) {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E)
    (TB : Hilbert16.OwningSymbols.TailBoundsOn (tailRequested p π R) T.atlas A E B
      (fun a => T.evaluate R hR W hW (A.test a) (E a)))
    (theta : ℝ) (hTB : TailSourceFactorOutput B TB.toTailLabelBoundsOn theta) :
    TailSourceFactorOutput B
      (normalTailBoundsOf T hR hW A E B TB).toTailLabelBoundsOn theta := by
  refine ⟨hTB.factor_nonnegative, hTB.common_precision, ?_, ?_⟩
  · obtain ⟨r, hr, hr', hj⟩ := hTB.reserve_dominates
    refine ⟨r, hr, hr', ?_⟩
    intro i sign j α ha word hw direction q node hm
    obtain ⟨q', hmech, _, hp, hl, hact⟩ :=
      normalTailBoundsOf_source_index T hR hW A E B TB i sign j α ha word hw direction q
    rw [hmech] at hm
    obtain ⟨s, hs, hi, hsign, hb, sub, hcost⟩ :=
      hj i sign j α ha word hw direction q' node hm
    refine ⟨s, hs, hi, hsign, hb, ?_, ?_⟩
    · rw [hact]
      exact sub
    · rw [hp, hl]
      exact hcost
  · intro i sign j α ha word hw direction q
    obtain ⟨q', hm, hc, hp, hl, hact⟩ :=
      normalTailBoundsOf_source_index T hR hW A E B TB i sign j α ha word hw direction q
    obtain ⟨s, hi, hs, hb, hm', hc', hp', hl', ha'⟩ :=
      hTB.sources_retained i sign j α ha word hw direction q'
    refine ⟨s, hi, hs, hb, ?_, hc.trans hc', hp'.trans_eq hp.symm, hl'.trans_eq hl.symm, ?_⟩
    · rw [hm]
      exact hm'
    · rw [hact]
      exact ha'

end Hilbert16.IndependentDerivatives
