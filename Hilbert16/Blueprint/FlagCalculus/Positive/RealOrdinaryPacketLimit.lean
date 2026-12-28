import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketRealCoefficientGerm
import Hilbert16.Blueprint.FlagCalculus.Positive.RealPacketOrdinaryJet
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport

/-!
# `RealOrdinaryPacketLimit`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Positive`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Actual real ordinary limits, tested on every real target sequence in
a smaller genuine room. Full iterated derivatives converge in operator
norm, holding all independent free inputs fixed.
Source: 04-calculus.tex:197–205,561–586. -/
structure RealOrdinaryPacketLimit (C : PacketCore Tag F n b) (f : Space (n + k) → ℝ) where
  value : Space n → ℝ
  analytic_at : AnalyticAt ℝ value b
  room : ℝ
  room_positive : 0 < room
  analytic : AnalyticOnNhd ℝ value (Metric.ball b room)
  room_inside : Metric.ball b room ⊆ C.ordinaryDomain
  zero_coefficient : ∀ sign, (C.tree.array sign).coeff 0 = packetRealCoefficientGerm value analytic_at
  convergence : ∀ (order : ℕ) (R : PacketRequest m n k b),
    ∃ R' : PacketRequest m n k b, R.Refines R' ∧
      (∀ t : Space n, (fun j => (t j : ℂ)) ∈ R'.ordinary.smaller → t ∈ Metric.ball b room) ∧
      ∀ T : PacketTargets C R',
        Tendsto (fun q => realPacketOrdinaryJet f order (T.point q) -
          iteratedFDeriv ℝ order value (packetOrdinaryInput (T.point q))) atTop (𝓝 0)
