import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Tails
/-! # Retained origins of supported symbol sources

One original source index carries all precision, cost and activity comparisons.
Source: `03-separation.tex:174–204`; `04-calculus.tex:407–452`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.OwningSymbols
open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Exact retained-product metadata belongs to one original packet source.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–452. -/
def PacketSourceRetainedOrigin {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    (B : DifferentiatedPacketBounds A E) (a : ι) (sign : Bool) (band : Fin m)
    (H : RateThreshold m) (reserve : ℝ) {eval : PacketEvaluation C (A.test a)}
    (source : PacketSource eval sign band H) : Prop :=
  ∃ base : PacketSourceIndex B.toUniformPacketBounds,
    base.member = a ∧ base.sign = sign ∧ base.band = band ∧
    HEq source.mechanism base.term.mechanism ∧ source.cost = base.term.cost ∧
    source.precision = reserve * base.term.precision ∧ source.costLower = base.term.costLower ∧
    ∀ z ∈ ((A.test a).geometry.room sign band).domain, H.Ready (A.test a).path z.re →
      source.value z ≠ 0 → z ∈ base.active

/-- The actual label bounds retain the same reserve for all selected sources.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–452. -/
def TailLabelBoundsRetainedOrigins {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    {L : ∀ a, TailEvalOn S V (E a)} (B : DifferentiatedPacketBounds A E)
    (TB : TailLabelBoundsOn S V A E B L) : Prop :=
  ∃ r : ℝ, TB.sourcePrecision = r * B.sourcePrecision ∧ r = (1 + B.joinReserve) / 2 ∧
  ∀ a sign j α ha word hw direction q,
    PacketSourceRetainedOrigin B a sign j TB.threshold r
      ((TB.sources a sign j α ha word hw direction).source q)

end Hilbert16.OwningSymbols
