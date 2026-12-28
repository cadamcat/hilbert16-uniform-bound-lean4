import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedWindowBandSeams
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledCommonFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The common comparison requests of a square

The equation packets use just the two gap transitions at each band.
The order and the physical leads may vary with the differentiated
words. Each old request includes the common ordinary neighborhood.
Source: `03-separation.tex:91–147,191–205`, `04-calculus.tex:46–77,795–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint JointGrowth

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u}

def CommonEquationSelections (S : RealSquarePacketSystem P) (V : ServedChart S.context) : Prop :=
  ∀ (upper : Fin m → ℝ), (∀ j, 0 < upper j) →
    ∃ (cap : Fin m → ℝ) (pos : ∀ j, 0 < cap j) (U : Set (ComplexSpace (n + q))),
      (∀ j, cap j ≤ upper j) ∧ IsOpen U ∧ Blueprint.complexify (Fin.append b u) ∈ U ∧
      ∀ words, ∃ (paid : ℕ) (model : Fin q → PacketRequest m (n + q) k (Fin.append b u))
        (leads : Fin q → ℝ), (∀ c, 0 ≤ leads c) ∧
        ∀ back : ℝ, let Q := windowWordRequest m k (Fin.append b u) words paid back Finset.univ pos
        ∃ (request : Fin q → PacketRequest m (n + q) k (Fin.append b u)),
          (∀ c, Q.Refines (request c)) ∧ (∀ c, (model c).SameBeforeCeiling (request c)) ∧
          (∀ c j, (request c).maximumJoinEpsilon j = cap j) ∧ (∀ c, U ⊆ (request c).ordinary.larger) ∧
          ∀ c, AngularWindowReadWithReserve (S.tuple.core c) V.chart V.power V.mark Q (request c) (leads c)

end Hilbert16.CleanRoom
