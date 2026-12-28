import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.Pending.BoundsTransfer
/-! # Formula transfer for agreeing packet evaluations

Agreeing evaluations have the same atom domains, lifts and jets, so a formula
evaluation on one weakening is a formula evaluation on the other, with the
same jet.
Source: 04-calculus.tex:95–109.
-/

noncomputable section

namespace Hilbert16.PreparedSourceFactors.BoundsAgreement

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem atomDomainAgree {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O}
    {E₁ : PacketEvaluation Q (T.weaken hS)} {E₂ : PacketEvaluation Q (T.weaken hW)}
    (h : EvaluationAgreement E₁ E₂)
    (hgeometry : (T.weaken hW).geometry = (T.weaken hS).geometry)
    (a : PacketAtom Q) : a.domain E₂ = a.domain E₁ := by
  cases a <;> simp [PacketAtom.domain, h.domain, h.backgroundRawDomain,
    h.cutoffDomain, hgeometry]

theorem atomLiftAgree {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O}
    {E₁ : PacketEvaluation Q (T.weaken hS)} {E₂ : PacketEvaluation Q (T.weaken hW)}
    (h : EvaluationAgreement E₁ E₂) (a : PacketAtom Q) :
    (a.evaluation E₂).lift = (a.evaluation E₁).lift := by
  cases a with
  | raw sign α => exact h.raw_lift sign α
  | backgroundRaw l sign α => exact h.backgroundRaw_lift l sign α
  | background sign j l => exact h.background_lift sign j l
  | logarithm sign j l => exact h.logarithm_lift sign j l
  | cutoff c => exact h.cutoff_lift c

theorem atomJetAgree {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O}
    {E₁ : PacketEvaluation Q (T.weaken hS)} {E₂ : PacketEvaluation Q (T.weaken hW)}
    (h : EvaluationAgreement E₁ E₂) (a : PacketAtom Q)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (a.evaluation E₂).jet word z = (a.evaluation E₁).jet word z := by
  cases a with
  | raw sign α => exact congrFun (congrFun (h.raw_jet sign α) word) z
  | backgroundRaw l sign α =>
      exact congrFun (congrFun (h.backgroundRaw_jet l sign α) word) z
  | background sign j l =>
      exact congrFun (congrFun (h.background_jet sign j l) word) z
  | logarithm sign j l =>
      exact congrFun (congrFun (h.logarithm_jet sign j l) word) z
  | cutoff c => exact congrFun (congrFun (h.cutoff_jet c) word) z

theorem rawJetAt {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O}
    {E₁ : PacketEvaluation Q (T.weaken hS)} {E₂ : PacketEvaluation Q (T.weaken hW)}
    (h : EvaluationAgreement E₁ E₂) (sign : Bool) (α : PacketLabel m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (E₂.raw sign α).jet word z = (E₁.raw sign α).jet word z :=
  congrFun (congrFun (h.raw_jet sign α) word) z

theorem backgroundRawJetAt {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O}
    {E₁ : PacketEvaluation Q (T.weaken hS)} {E₂ : PacketEvaluation Q (T.weaken hW)}
    (h : EvaluationAgreement E₁ E₂) (l : Fin m) (sign : Bool) (α : PacketLabel m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (E₂.backgroundRaw l sign α).jet word z = (E₁.backgroundRaw l sign α).jet word z :=
  congrFun (congrFun (h.backgroundRaw_jet l sign α) word) z

theorem backgroundJetAt {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O}
    {E₁ : PacketEvaluation Q (T.weaken hS)} {E₂ : PacketEvaluation Q (T.weaken hW)}
    (h : EvaluationAgreement E₁ E₂) (sign : Bool) (j l : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (E₂.background sign j l).jet word z = (E₁.background sign j l).jet word z :=
  congrFun (congrFun (h.background_jet sign j l) word) z

theorem cutoffJetAt {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O}
    {E₁ : PacketEvaluation Q (T.weaken hS)} {E₂ : PacketEvaluation Q (T.weaken hW)}
    (h : EvaluationAgreement E₁ E₂) (c : Q.Cutoff)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (E₂.cutoff c).jet word z = (E₁.cutoff c).jet word z :=
  congrFun (congrFun (h.cutoff_jet c) word) z

def transferFormula {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {T : PacketTest F n b O}
    {hS : S.Refines O} {hW : W.Refines O}
    {E₁ : PacketEvaluation Q (T.weaken hS)} {E₂ : PacketEvaluation Q (T.weaken hW)}
    {f : PacketFormula Q} {D : Set ℂ}
    (h : EvaluationAgreement E₁ E₂)
    (hgeometry : (T.weaken hW).geometry = (T.weaken hS).geometry)
    (hinput : (T.weaken hW).input = (T.weaken hS).input)
    (FE : FormulaEvaluation E₁ f D) :
    FormulaEvaluation E₂ f D := by
  refine { atom_domains := ?_, jet := FE.jet, local_formula := ?_ }
  · intro a ha
    rw [atomDomainAgree h hgeometry a]
    exact FE.atom_domains a ha
  · intro z hz
    obtain ⟨V, v, hVopen, hVinput, hrepresentatives, hregular, hjet⟩ := FE.local_formula z hz
    refine ⟨V, v, hVopen, ?_, ?_, hregular, ?_⟩
    · simpa only [hinput] using hVinput
    · simpa only [atomLiftAgree h] using hrepresentatives
    · intro word
      rw [hjet word, hinput]

end Hilbert16.PreparedSourceFactors.BoundsAgreement
