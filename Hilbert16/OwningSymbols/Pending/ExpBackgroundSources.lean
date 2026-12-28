import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.ExpBackgroundDefs
import Hilbert16.OwningSymbols.ExpBackgroundEval
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
/-!
# Source decompositions of the background exponential

Source: 03-separation.tex:174–205; 04-calculus.tex:403–489.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m) (hp : p.val + 1 < m)
  (hp0 : 0 < p.val) (l : Fin m) (next : CoefTail C D (nextBand p hp) 0)
  (control : ExpBackgroundProductControl C D p hp l next)

/-- Choose the exponential's actual source lists together with their
original mechanisms, costs, activity and both relative half factors. The
stored common precision and reserve are retained at the same choice.
Source: 03-separation.tex:174–204; 04-calculus.tex:403–489. -/
theorem expBackgroundSources_with_source_controls_exists :
    ∀ (BA : BandAtlas (expBackgroundBandData C D p hp hp0 l next control)) (R : PacketRequest m n k b)
      (hR : PrefixTailRequest p 0 R), TailUsesGuarded R →
      ∀ (W : PacketRequest m n k b) (hW : (symbolDemand C p hp R).Refines W)
      (ι : Type) (A : ControlledPacketTests F b W ι)
      (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
      PacketLabelGrowth A E (symbolDemand C p hp R) K →
      ∃ Hs : RateThreshold m, (∀ e ∈ Hs.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∃ (count : ℕ) (prec P reserve : ℝ), 0 < prec ∧ 0 < reserve ∧ reserve < 1 ∧
      (1 / 2 : ℝ) * B.sourcePrecision ≤ prec ∧ B.joinReserve ≤ reserve ∧
      ∀ H : RateThreshold m, (∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons) →
        (∀ e ∈ Hs.comparisons, e ∈ H.comparisons) →
        ∃ sources : ∀ a sign (j : Fin m) α, (bandPart p 0 R).RequestedMainLabel sign ⟨j.castSucc, α⟩ →
            ∀ word ∈ (bandPart p 0 R).derivatives, ∀ direction,
              TailSourcesOn (expBackgroundEval C D p hp hp0 l next control BA R hR W hW (A.test a) (E a))
                sign j α word direction H,
          (∀ a sign j α ha word hw direction,
            (sources a sign j α ha word hw direction).count ≤ count) ∧
          (∀ a sign j α ha word hw direction q,
            prec ≤ ((sources a sign j α ha word hw direction).source q).precision) ∧
          (∀ a sign j α ha word hw direction q,
            ((sources a sign j α ha word hw direction).source q).prefactor ≤ P) ∧
          (∀ a sign j α ha word hw direction q,
            prec ≤ ((sources a sign j α ha word hw direction).source q).costLower) ∧
          (∀ a sign j α ha word hw direction q (j' : Fin m),
            ((sources a sign j α ha word hw direction).source q).mechanism.joinIndex = some j' →
            ∃ s : PacketSourceIndex B.toUniformPacketBounds, s.term.mechanism.joinIndex = some j' ∧
              s.member = a ∧ s.sign = sign ∧ s.band = j ∧
              (∀ z ∈ ((A.test a).geometry.room sign j).domain, H.Ready (A.test a).path z.re →
                ((sources a sign j α ha word hw direction).source q).value z ≠ 0 →
                  z ∈ s.active) ∧
              B.joinReserve * (s.term.precision * s.term.costLower) ≤
                reserve * (((sources a sign j α ha word hw direction).source q).precision *
                  ((sources a sign j α ha word hw direction).source q).costLower)) ∧
          (∀ a sign j α ha word hw direction q,
            ∃ s : PacketSourceIndex B.toUniformPacketBounds,
              s.member = a ∧ s.sign = sign ∧ s.band = j ∧
              HEq ((sources a sign j α ha word hw direction).source q).mechanism s.term.mechanism ∧
              ((sources a sign j α ha word hw direction).source q).cost = s.term.cost ∧
              (1 / 2 : ℝ) * s.term.precision ≤
                ((sources a sign j α ha word hw direction).source q).precision ∧
              (1 / 2 : ℝ) * s.term.costLower ≤
                ((sources a sign j α ha word hw direction).source q).costLower ∧
              ∀ z ∈ ((A.test a).geometry.room sign j).domain, H.Ready (A.test a).path z.re →
                ((sources a sign j α ha word hw direction).source q).value z ≠ 0 → z ∈ s.active) := by
  intro BA R hR _ W hW ι A E B _ _
  refine exponentialBandSources C p l (bandPart p 0 R) W hW.2.2.2.2.2.2.2.2.2.2.1
    (fun _ hw => hW.2.2.1 (symbolDemand_derivatives C p hp R hw)) ι A E B
    (fun a => expBackgroundEval C D p hp hp0 l next control BA R hR W hW (A.test a) (E a))
    ?_ (fun a => (expBackgroundEval_spec C D p hp hp0 l next control BA R hR W hW
      (A.test a) (E a)).2.1)
    (fun a sign j α => (expBackgroundEval_spec C D p hp hp0 l next control BA R hR W hW
      (A.test a) (E a)).2.2 sign ⟨j.castSucc, α⟩)
  intro a sign j α ha
  have level : j = p := Fin.ext (bandPart_label_level ha)
  subst j
  by_cases eq : (⟨p.castSucc, α⟩ : PacketLabel m) = ⟨p.castSucc, 0⟩
  · rw [eq, (expBackgroundEval_spec C D p hp hp0 l next control BA R hR W hW
      (A.test a) (E a)).1]
  · rw [(expBackgroundEval_domain_off C D p hp hp0 l next control BA R hR W hW
      (A.test a) (E a)).1 sign _ eq rfl]
    exact Set.subset_univ _

/-- The selected decompositions retain the bounds and the join inequalities.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–452. -/
theorem expBackgroundSources_exists :
    ∀ (BA : BandAtlas (expBackgroundBandData C D p hp hp0 l next control)) (R : PacketRequest m n k b)
      (hR : PrefixTailRequest p 0 R), TailUsesGuarded R →
      ∀ (W : PacketRequest m n k b) (hW : (symbolDemand C p hp R).Refines W)
      (ι : Type) (A : ControlledPacketTests F b W ι)
      (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
      PacketLabelGrowth A E (symbolDemand C p hp R) K →
      ∃ Hs : RateThreshold m, (∀ e ∈ Hs.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∃ (count : ℕ) (prec P reserve : ℝ), 0 < prec ∧ 0 < reserve ∧ reserve < 1 ∧
      ∀ H : RateThreshold m, (∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons) →
        (∀ e ∈ Hs.comparisons, e ∈ H.comparisons) →
        ∃ sources : ∀ a sign (j : Fin m) α, (bandPart p 0 R).RequestedMainLabel sign ⟨j.castSucc, α⟩ →
            ∀ word ∈ (bandPart p 0 R).derivatives, ∀ direction,
              TailSourcesOn (expBackgroundEval C D p hp hp0 l next control BA R hR W hW (A.test a) (E a))
                sign j α word direction H,
          (∀ a sign j α ha word hw direction,
            (sources a sign j α ha word hw direction).count ≤ count) ∧
          (∀ a sign j α ha word hw direction q,
            prec ≤ ((sources a sign j α ha word hw direction).source q).precision) ∧
          (∀ a sign j α ha word hw direction q,
            ((sources a sign j α ha word hw direction).source q).prefactor ≤ P) ∧
          (∀ a sign j α ha word hw direction q,
            prec ≤ ((sources a sign j α ha word hw direction).source q).costLower) ∧
          (∀ a sign j α ha word hw direction q (j' : Fin m),
            ((sources a sign j α ha word hw direction).source q).mechanism.joinIndex = some j' →
            ∃ s : PacketSourceIndex B.toUniformPacketBounds, s.term.mechanism.joinIndex = some j' ∧
              s.member = a ∧ s.sign = sign ∧ s.band = j ∧
              (∀ z ∈ ((A.test a).geometry.room sign j).domain, H.Ready (A.test a).path z.re →
                ((sources a sign j α ha word hw direction).source q).value z ≠ 0 →
                  z ∈ s.active) ∧
              B.joinReserve * (s.term.precision * s.term.costLower) ≤
                reserve * (((sources a sign j α ha word hw direction).source q).precision *
                  ((sources a sign j α ha word hw direction).source q).costLower)) := by
  intro BA R hR hG W hW ι A E B K hK
  obtain ⟨Hs, hHs, count, prec, P, reserve, hprec, hres0, hres1, _, _, hsrc⟩ :=
    expBackgroundSources_with_source_controls_exists C D p hp hp0 l next control
      BA R hR hG W hW ι A E B K hK
  refine ⟨Hs, hHs, count, prec, P, reserve, hprec, hres0, hres1, ?_⟩
  intro H hHB hHS
  obtain ⟨sources, hcount, hprecision, hpref, hcost, hjoin, _⟩ := hsrc H hHB hHS
  exact ⟨sources, hcount, hprecision, hpref, hcost, hjoin⟩

end

end Hilbert16.OwningSymbols
