import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `PacketRestriction`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Arithmetic`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A change of packet may shrink working domains but preserves the actual
background atlas, local logarithms and real lift. Cofinality is tested against
every actual real target sequence. Source: 04-calculus.tex:280–313,623–650. -/
structure PacketRestriction (C D : PacketCore Tag F n b) where
  backgroundAtlas : D.backgroundAtlas = C.backgroundAtlas
  background : D.background = C.background
  logarithm : D.logarithm = C.logarithm
  lift : D.realLift = C.realLift
  real_subset : D.realDomain ⊆ C.realDomain
  cofinal : ∀ R : PacketRequest m n k b,
    ∃ R' : PacketRequest m n k b, R.Refines R' ∧
      ∀ T : PacketTargets C R', ∀ᶠ q in atTop, T.point q ∈ D.realDomain
