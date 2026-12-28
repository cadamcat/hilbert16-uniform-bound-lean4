import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Pending.FringeTail
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Pending.TailBoundsRestrict
import Hilbert16.OwningSymbols.Tails
/-! # Literal restriction retains the same tail source factors -/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Restriction copies each requested source at the included label and word.
Apply the input certificate to that same source index, preserving the whole
mechanism, cost, both inequalities and threshold-qualified activity. Every
displayed scalar is a literal projection of the original bounds.
Source: 03-separation.tex:174–204; 04-calculus.tex:356–402,407–452. -/
theorem fringeTailBoundsRestrict_factor_output {S S' : PacketRequest m n k b}
    {V : PacketAtlas Tag F n b} {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E} {L : ∀ i, TailEvalOn S V (E i)}
    (hl : S'.labels ⊆ S.labels) (hu : ∀ u ∈ S'.domainUses, u ∈ S.domainUses)
    (hb : S'.backstep ≤ S.backstep) (hd : S'.derivatives ⊆ S.derivatives) (ht : ∀ t ∈ S'.transitions, t ∈ S.transitions)
    (TB : Hilbert16.OwningSymbols.TailBoundsOn S V A E B L) {theta : ℝ}
    (hTB : TailSourceFactorOutput B TB.toTailLabelBoundsOn theta) :
    TailSourceFactorOutput B
        (fringeTailBoundsRestrict hl hu hb hd ht TB).toTailLabelBoundsOn theta ∧
      (fringeTailBoundsRestrict hl hu hb hd ht TB).sourcePrecision = TB.sourcePrecision ∧
      (fringeTailBoundsRestrict hl hu hb hd ht TB).lossFactor = TB.lossFactor ∧
      (fringeTailBoundsRestrict hl hu hb hd ht TB).lossOffset = TB.lossOffset := by
  refine ⟨{
    factor_nonnegative := hTB.factor_nonnegative
    common_precision := hTB.common_precision
    reserve_dominates := by
      obtain ⟨r, hr, h1, paid⟩ := hTB.reserve_dominates
      refine ⟨r, hr, h1, ?_⟩
      intro i sign j α ha word hw direction q p hp
      obtain ⟨s, hs, hi, hsign, hj, hactive, hcost⟩ :=
        paid i sign j α (tail_requested_inclusion hl hu ha) word (hd hw) direction q p hp
      refine ⟨s, hs, hi, hsign, hj, ?_, hcost⟩
      intro z hz
      exact hactive ⟨tail_region_inclusion (T := A.test i) (h' := ((L i).restrict hl hu hb).room)
        (h := (L i).room) hl hu hb hz.1, hz.2⟩
    sources_retained := ?_
  }, rfl, rfl, rfl⟩
  intro i sign j α ha word hw direction q
  obtain ⟨s, hmember, hsign, hband, hmech, hcost, hprec, hlower, hactive⟩ :=
    hTB.sources_retained i sign j α (tail_requested_inclusion hl hu ha) word (hd hw) direction q
  refine ⟨s, hmember, hsign, hband, hmech, hcost, hprec, hlower, ?_⟩
  intro z hz
  exact hactive ⟨tail_region_inclusion (T := A.test i) (h' := ((L i).restrict hl hu hb).room)
    (h := (L i).room) hl hu hb hz.1, hz.2⟩

end Hilbert16.IndependentDerivatives
