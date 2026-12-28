import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundTail
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundAtlas
import Hilbert16.OwningSymbols.BackgroundEval
import Hilbert16.OwningSymbols.Pending.BackgroundDemandMono
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.TailDemandWords
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # An actual background tail with a source supplier

Source: 03-separation.tex:91–205; 04-calculus.tex:101–158,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The background construction fixes factor one before the request and
family. Each full bound witness is returned with its own source certificate.
Source: 03-separation.tex:91–205; 04-calculus.tex:101–158,403–489. -/
theorem backgroundTail_factorTransport (C : PacketCore Tag F n b) (D : PacketData C)
    (l p : Fin m) (π : Space p.val) :
    TailFactorTransport (backgroundTailCoreOf C D l p π) (fun _ => 1) := by
  intro R hR hG W hW ι A E B _K _hK _hside
  exact ⟨(backgroundTailBoundsOf C l p π R hR hG W hW ι A E B).val,
    (backgroundTailBoundsOf C l p π R hR hG W hW ι A E B).property⟩

/-- Construct the restricted background tail with its full factor-one
supplier and its original coefficient support and derivative orders.
Source: 04-calculus.tex:101–158,403–489. -/
theorem backgroundTail_with_source_controls (C : PacketCore Tag F n b) (D : PacketData C)
    (l p : Fin m) (π : Space p.val) :
    ∃ T : PacketTailCore C D p π (fun sign => (C.backgroundAtlas l).raw sign ⟨p.castSucc, π⟩),
      (∀ sign ν, (T.atlas.tree.array sign).coeff ν =
        if ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩ then
          ((C.backgroundAtlas l).tree.array sign).coeff ν else 0) ∧
        T.KeepsOrders ∧ TailFactorTransport T (fun _ => 1) := by
  exact ⟨backgroundTailCoreOf C D l p π,
    (backgroundTailCoreOf_spec C D l p π).1,
    (backgroundTailCoreOf_spec C D l p π).2,
    backgroundTail_factorTransport C D l p π⟩

end Hilbert16.IndependentDerivatives

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}

theorem backgroundTailCoreOf_readsWords (l : Fin m) :
    TailDemandReadsWords (backgroundTailCoreOf C D l p π) :=
  fun _ _ sub => sub

end Hilbert16.OwningSymbols
