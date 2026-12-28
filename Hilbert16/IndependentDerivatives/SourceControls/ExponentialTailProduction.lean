import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.ExponentialBandControls
import Hilbert16.IndependentDerivatives.SourceControls.LastBackstep
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
/-! # Background exponential tails with source-bearing full bounds

Source: 03-separation.tex:174–204; 04-calculus.tex:315–354,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Construct the background exponential tail by descending through the bands,
retaining the actual coefficient tails and both derivative orders. Each finite
request has a positive source factor fixed before its controlled family. The original finite formulas are retained on longer
backward intervals, 03-separation.tex:1380–1392 and 04-calculus.tex:46–77,315–354,356–402. -/
theorem expBackgroundTail_with_source_controls
    (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m)
    (hp : 0 < p.val) (l : Fin m) :
    ∃ T : PacketTailCore C D p 0 (fun sign => liftedExp (C.background sign p l)),
      T.KeepsOrders ∧ ∃ theta : PacketRequest m n k b → ℝ,
        (∀ R, 0 < theta R) ∧ TailFactorTransport T theta ∧ TailBackstepStable T := by
  suffices h : ∀ d : ℕ, ∀ p : Fin m, 0 < p.val → m ≤ d + p.val + 1 → ∀ l : Fin m,
      ∃ T : PacketTailCore C D p 0 (fun sign => liftedExp (C.background sign p l)),
        T.KeepsOrders ∧ ∃ theta : PacketRequest m n k b → ℝ,
          (∀ R, 0 < theta R) ∧ TailFactorTransport T theta ∧ TailBackstepStable T from h m p hp (by omega) l
  intro d
  induction d with
  | zero =>
    intro p hp hd l
    have hlast : p.val + 1 = m := by have := p.isLt; omega
    exact ⟨expBackgroundLastTailCoreOf C D p hp hlast l,
      expBackgroundLastTailCoreOf_keepsOrders C D p hp hlast l,
      fun _ => (1 / 2 : ℝ), fun _ => by norm_num,
      expBackgroundLastTailCoreOf_factorTransport C D p hp hlast l,
      lastExp_backstep C D p hp hlast l⟩
  | succ d ih =>
    intro p hp hd l
    by_cases hlast : p.val + 1 = m
    · exact ⟨expBackgroundLastTailCoreOf C D p hp hlast l,
        expBackgroundLastTailCoreOf_keepsOrders C D p hp hlast l,
        fun _ => (1 / 2 : ℝ), fun _ => by norm_num,
        expBackgroundLastTailCoreOf_factorTransport C D p hp hlast l,
      lastExp_backstep C D p hp hlast l⟩
    · have hp' : p.val + 1 < m := by have := p.isLt; omega
      obtain ⟨T, hT, theta, hpositive, hfactor⟩ := ih (nextBand p hp') (Nat.succ_pos _)
        (by simp only [nextBand]; omega) l
      exact expBackgroundTail_step_with_source_controls C D p hp' hp l ⟨_, T, hT⟩ rfl
        ⟨theta, hpositive, hfactor⟩

end Hilbert16.IndependentDerivatives
