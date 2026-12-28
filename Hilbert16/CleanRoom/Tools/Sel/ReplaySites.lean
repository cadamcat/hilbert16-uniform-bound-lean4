import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.TaylorSliceSel
/-! # Independent argument comparisons in a Taylor lift, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U W : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

namespace CommonInputs

variable {extra : ℕ} (p q : CommonInputs U W extra)

end CommonInputs

namespace LiftRequest

variable (R : LiftRequest X I L)

/-- Preserve the actual function on each smaller evaluation room. A passive argument
may be inserted, for instance in an affine log remainder with zero
coefficient for the added coordinate. The requested derivatives
are taken with the old free coordinates fixed.
Source: `05-elimination.tex:264–281,310–332,439–493`. -/

def compareArgumentsSel (fr : Fin kF → Fin X.k) (V : Segment X I E) (ρ : ℕ → ℝ) (power order accuracy : ℕ)
    (s t : AnalyticSite source) (σ : Fin s.call.arity ↪o Fin t.call.arity) : Prop :=
  let U := s.before
  let W := t.before
  ∃ (p : CommonInputs U W R.mode.fresh) (_h : I.Earlier W) (suffix : W.Earlier E),
    p.retains ∧ s.ordinaryRoom ∧ t.ordinaryRoom ∧
    (∀ z ∈ t.call.room, t.call.eval z = s.call.eval (z ∘ σ)) ∧
    MapsTo (fun z => z ∘ σ) t.call.room s.call.room ∧
    R.OrdinaryComparison p accuracy s.values (fun x => t.values x ∘ σ) ∧
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ᶠ a in atTop, ∀ x ∈ V.boxAtSel fr W (V.hitAt W suffix a) (c * V.hitScale ρ a ^ power),
      x ∈ W.field.core.realDomain ∧ p.project x ∈ U.field.core.realDomain ∧
      t.values x ∈ t.call.room ∧ s.values (p.project x) ∈ s.call.room ∧
      ∀ j, j ≤ order →
        ‖iteratedFDeriv ℝ j (fun z =>
          t.values (V.freezeAtSel fr W (V.hitAt W suffix a) z) ∘ σ - s.values (p.project (V.freezeAtSel fr W (V.hitAt W suffix a) z))) x‖ ≤
          K * V.hitScale ρ a ^ accuracy

end LiftRequest

end Hilbert16.CleanRoom


