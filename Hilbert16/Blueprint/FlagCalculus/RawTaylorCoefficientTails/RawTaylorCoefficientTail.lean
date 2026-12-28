import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedRawTaylorCoefficients
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.RawTaylorSupport
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.Retest.FormalArray

/-!
# `RawTaylorCoefficientTail`

One declaration of `Hilbert16.Blueprint.FlagCalculus.RawTaylorCoefficientTails`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- The actual later tail of a fixed finite coefficient formula.
Its two local inclusions retain every independent germ and old lift.
Source: 04-calculus.tex:1068–1087. -/
structure RawTaylorCoefficientTail (S : RealSquarePacketSystem P)
    {start : Fin (m + 1)} (V : LaterTailAtlas Tag F (n + q) (Fin.append b root) start)
    (band : Fin m) (oldPrefix : Space band.val) (a : ℝ) where
  atlas : LaterTailAtlas Tag F (n + q) (Fin.append b root) (owningTailStart band)
  data : LaterTailData S.context atlas
  toFixed : ∀ sign, LocalLiftedInclusion (atlas.raw sign ⟨owningTailStart band, 0⟩)
    (liftedRawOwningTaylorCoefficient P V.coefficientFamily sign band oldPrefix a)
  fromFixed : ∀ sign, LocalLiftedInclusion
    (liftedRawOwningTaylorCoefficient P V.coefficientFamily sign band oldPrefix a)
    (atlas.raw sign ⟨owningTailStart band, 0⟩)
  zero_children : oldPrefix = 0 → a = 0 → ∀ sign,
    (∀ v ∈ V.tree.children sign band 0, 0 ≤ v) → ∀ (j : Fin m) (α : Space j.val),
    IsLaterTailLabel (owningTailStart band) ⟨j.castSucc, α⟩ →
      atlas.tree.children sign j α = V.tree.children sign j α
  zero_raw_to : oldPrefix = 0 → a = 0 → ∀ sign,
    0 ∈ V.tree.children sign band 0 →
    (∀ v ∈ V.tree.children sign band 0, 0 ≤ v) → ∀ α,
    IsLaterTailLabel (owningTailStart band) α →
      LocalLiftedInclusion (atlas.raw sign α) (V.raw sign α)
  zero_raw_from : oldPrefix = 0 → a = 0 → ∀ sign,
    0 ∈ V.tree.children sign band 0 →
    (∀ v ∈ V.tree.children sign band 0, 0 ≤ v) → ∀ α,
    IsLaterTailLabel (owningTailStart band) α →
      LocalLiftedInclusion (V.raw sign α) (atlas.raw sign α)
  zero_coefficient : oldPrefix = 0 → a = 0 → ∀ sign,
    (∀ v ∈ V.tree.children sign band 0, 0 ≤ v) → ∀ ν : Space m,
    IsLaterTailLabel (owningTailStart band) (PacketLabel.leaf m ν) →
      (atlas.tree.array sign).coeff (exponentOfCoordinates m ν) =
        (V.tree.array sign).coeff (exponentOfCoordinates m ν)
