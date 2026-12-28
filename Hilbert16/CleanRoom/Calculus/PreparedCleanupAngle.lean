import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveFringeSymbolDemands
import Hilbert16.CleanRoom.Calculus.PositiveNegativeJetsParts
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.SolvedUniformCleanupCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.Retest.FormalArray
/-! # The angle of finite window cleanup -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}

/-- With a common rate and reading angle for the negative-prefix values,
one cleanup angle works for every derivative word on the fixed transition
requests. The side floor of the finite symbol demands absorbs the word
length. Source: `04-calculus.tex:458–481,494–537`. -/
theorem exists_preparedCleanupAngle (hm : 0 < m) (request : PacketRequest m n k b)
    (positive : C.tree.array.IsPositive) (pruned : ZeroPrefixPruned C)
    {rate readAngle : ℝ} (rate0 : 0 < rate) (angle0 : 0 < readAngle) :
    ∃ angle, 0 < angle ∧ angle ≤ readAngle ∧
      ∀ d : ℕ, ∃ (E : List (PacketRequest m n k b)) (J : ℕ) (U : Set (ComplexSpace n)) (sideFloor : ℝ),
        IsOpen U ∧ complexify b ∈ U ∧
        ∀ (words : PacketRequest m n k b), KeepsLabels request words →
          ∀ {room T : Set (ComplexSpace n)} (c : CoreConfiguration D S room words),
            OwningSymbols.wordBound c.request' ≤ d →
            J ≤ (D.plan c.Q).working.jetOrder → J ≤ (D.plan c.Q).working.taylorOrder →
            (D.plan c.Q).working.ordinary.larger ⊆ U →
            sideFloor ≤ (D.plan c.Q).working.minimumSideWeight → c.Asked → c.Demands E →
            CommonFar c.A c.A.threshold →
            (∀ sign (j : Fin m) (π : Space j.val) (a : ℝ), π = 0 →
              a ∈ C.tree.children sign j π → a < 0 →
              ∀ terminal : (PacketLabel.child j π a).1 = Fin.last m,
                T ⊆ (C.coefficient sign ((PacketLabel.child j π a).terminalExponent terminal)).domain) →
            (D.plan c.Q).working.ordinary.larger ⊆ T → c.AnglesBelow angle →
            ∀ {selected : c.Point → Prop},
              c.NegativeValuesAtOn (retainedChain hm C D positive) rate selected →
              ∃ q₀ : ℕ, ∀ p : c.Point, selected p →
                ForwardTarget c.A (rateGapLevelThreshold m (q₀ : ℝ)) p.i p.z → c.Bound 1 p := by
  obtain ⟨angle, anglePositive, angleLe, normalize⟩ :=
    exists_cleanupAngleForWordValues (D := D) (S := S) request rate0 angle0 (loss := 1) one_pos
  refine ⟨angle, anglePositive, angleLe, ?_⟩
  intro d
  let η : ℝ := 1 / ((d : ℝ) + 1)
  have denominator : 0 < (d : ℝ) + 1 := by positivity
  have ηPositive : 0 < η := div_pos one_pos denominator
  obtain ⟨E, J, U, sideFloor, openU, memU, growth⟩ :=
    JointGrowth.fringeSymbolGrowth_of_retained_at_rate hm C D S positive d ηPositive
  refine ⟨E, J, U, sideFloor, openU, memU, ?_⟩
  intro words same room T c hd jet taylor fit side asked demands common terminal inside angles selected values
  have wordBound : (OwningSymbols.wordBound c.request' : ℝ) ≤ d := by exact_mod_cast hd
  have loss : (OwningSymbols.wordBound c.request' : ℝ) * η ≤ 1 := by
    unfold η
    rw [mul_one_div]
    exact (div_le_one denominator).2 (wordBound.trans (by linarith))
  exact normalize words same c (retainedChain hm C D positive) positive pruned terminal inside angles
    ηPositive.le loss (growth room words c hd jet taylor fit side asked demands common) values

#print axioms exists_preparedCleanupAngle

end Hilbert16.CleanRoom.Series
