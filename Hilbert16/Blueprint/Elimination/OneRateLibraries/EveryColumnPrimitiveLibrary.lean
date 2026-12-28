import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `EveryColumnPrimitiveLibrary`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateLibraries`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

/-- A primitive library with the stronger whole-band safety of the one-rate
construction. Every covered finite-request family, with an evaluation covering its
demands on the working windows of a threshold made of the family's comparisons,
admits an actual packet response whose columns, including entering-collar
windows, are all safe.
The threshold and growth constant are common to that entire family.
Source: `07-regular.tex:24–59,528–566,574–639`. -/
structure EveryColumnPrimitiveLibrary {a : ℕ} {K : ScalarKernel a}
    (model : PrimitiveCertificate K) where
  library : RetestablePrimitiveLibrary model
  /-- On a covered family the one-rate primitive gives the improved bound on every eligible
  column.
  See 07-regular.tex:528–566,574–639 and 04-calculus.tex:59–70. -/
  every_column : ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
    (C : RealFlagCoordinates F n b) (A : PrimitiveFlagMap model C) (word : List (Fin a))
    (R : PacketRequest m n k b) (ι : Type)
    (T : ControlledPacketTests F b ((library.packet m n k F b C A word).data.plan R).working ι),
    T.Covers ((library.packet m n k F b C A word).data.plan R).comparisons →
    ∀ E : ∀ i, PacketEvaluation (library.packet m n k F b C A word).core (T.test i),
    (∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (z : ℂ), (T.test i).InWindow H z.re →
        (T.test i).CoverAt (E i).domain (E i).backgroundRawDomain z) →
    ∃ response : PacketResponse T E, ∀ i u,
      (response.family.test i).path.start < u →
      response.bounds.threshold.Ready (response.family.test i).path u →
      SafeColumn (response.evaluation i) response.bounds.threshold response.bounds.constant u
