import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `PacketTuple`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Arithmetic`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Finitely many actual packets on one common flag and background chart.
Only their ordinary argument neighborhoods may differ.
Source: 04-calculus.tex:280–313. -/
structure PacketTuple (C : PacketCore Tag F n b) (s : ℕ) where
  core : Fin s → PacketCore Tag F n b
  data : ∀ i, PacketData (core i)
  path_supply : ∀ i, PacketPathSupply (core i) (data i)
  backgroundAtlas : ∀ i, (core i).backgroundAtlas = C.backgroundAtlas
  background : ∀ i, (core i).background = C.background
  logarithm : ∀ i, (core i).logarithm = C.logarithm
  lift : ∀ i, (core i).realLift = C.realLift
  free_domain : ∀ i, (core i).freeDomain = C.freeDomain
