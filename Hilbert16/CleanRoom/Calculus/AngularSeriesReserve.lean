import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularProductReserveTransport
import Hilbert16.CleanRoom.Calculus.AngularTailReserveTransport
import Hilbert16.IndependentDerivatives.SourceControls.ConstTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.InstalledSumTransport
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SumTailFactors
import Hilbert16.IndependentDerivatives.SourceControls.Pending.TailFactorMonotone
import Hilbert16.IndependentDerivatives.SourceControls.SumTail
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Pending.SumEvaluation
import Hilbert16.OwningSymbols.Pending.SummandRequests
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.PolyAssemblyBase
/-! # The source reserve in finite series operations

The installed sum and product constructors keep the selected tail
coefficients and their source costs. Each coefficient of a locally finite
series spends only the reserve depth of its own finite calculation.
Source: 03-separation.tex:91–112,174–205; 04-calculus.tex:245–313,407–429.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The sum copies the source terms of its two summands. -/
theorem sumTail_reserveTransport {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    (depth₁ depth₂ : PacketRequest m n k b → ℕ)
    (h₁ : TailReserveTransport T₁ depth₁) (h₂ : TailReserveTransport T₂ depth₂) :
    TailReserveTransport (sumTailCoreOf T₁ T₂)
      (fun R => depth₁ (summandRequest T₁.atlas T₂.atlas R) +
        depth₂ (summandRequest T₁.atlas T₂.atlas R)) := by
  intro R hR hG W hW ι A E B K hK hside
  have SS := summandSpec (p := p) (π := π) (n := n) (k := k) (b := b) T₁.atlas T₂.atlas
  obtain ⟨TB₁, hTB₁⟩ := h₁ _ (SS.tail R hR) (SS.guarded R hG) W
    ((firstSummandLeafDemand_refines T₁ T₂ R hR).trans hW) ι A E B K
    (PacketLabelGrowth.of_refines (firstSummandLeafDemand_refines T₁ T₂ R hR) hK)
    ((le_max_left _ _).trans ((le_max_left _ _).trans hside))
  obtain ⟨TB₂, hTB₂⟩ := h₂ _ (SS.tail R hR) (SS.guarded R hG) W
    ((secondSummandLeafDemand_refines T₁ T₂ R hR).trans hW) ι A E B K
    (PacketLabelGrowth.of_refines (secondSummandLeafDemand_refines T₁ T₂ R hR) hK)
    ((le_max_right _ _).trans ((le_max_left _ _).trans hside))
  refine ⟨sumTailBoundsFromInputs T₁ T₂ R hR W hW ι A E B TB₁ TB₂ K hK
    ((le_max_right _ _).trans hside), ?_⟩
  have hspec := fun a => (sumEvaluation_with_zero T₁ T₂ R
    (T₁.evaluate _ (SS.tail R hR) W ((firstSummandLeafDemand_refines T₁ T₂ R hR).trans hW)
      (A.test a) (E a))
    (T₂.evaluate _ (SS.tail R hR) W ((secondSummandLeafDemand_refines T₁ T₂ R hR).trans hW)
      (A.test a) (E a))).choose_spec.1
  let depth := depth₁ (summandRequest T₁.atlas T₂.atlas R) + depth₂ (summandRequest T₁.atlas T₂.atlas R)
  have shrink {d : ℕ} (h : d ≤ depth) : B.joinReserve ^ depth ≤ B.joinReserve ^ d := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg B.joinReserve_positive.le _) (pow_le_one₀
      B.joinReserve_positive.le B.joinReserve_lt_one.le)
  exact sumLabelBoundsOfInputs_factor_output T₁ T₂ R A E B _ _ _ hspec TB₁ TB₂ _
    (hTB₁.mono (pow_nonneg B.joinReserve_positive.le depth) (shrink (Nat.le_add_right ..)))
    (hTB₂.mono (pow_nonneg B.joinReserve_positive.le depth) (shrink (Nat.le_add_left ..)))


variable {C : PacketCore Tag F n b} {D : PacketData C} {p i : Fin m} {hi : i.val + 1 < m}
  {π π' : Space p.val}

/-- A coefficient can use the reserve of the original reply at the depth
of its own finite expansion. -/
def CoefTailHasReserve (x : CoefTail C D p π) : Prop :=
  ∃ depth, TailReserveTransport x.tail depth

/-- Only the coefficients of the actual series are used. -/
def TailSeriesHasReserve (s : TailSeries C D i hi) : Prop := ∀ a, CoefTailHasReserve (s.coef a)

theorem coefTailZero_hasReserve : CoefTailHasReserve (CoefTail.zero C D p π) :=
  ⟨fun _ => 0, tailReserveTransport_of_unit (coefTailZero_factorTransport C D p π)⟩

theorem coefTailConst_hasReserve (c : ℂ) : CoefTailHasReserve (CoefTail.const C D p π c) :=
  ⟨fun _ => 0, tailReserveTransport_of_unit (constCoef_factorTransport C D p π c)⟩

theorem coefTailCast_hasReserve (same : π = π') (x : CoefTail C D p π) (hx : CoefTailHasReserve x) :
    CoefTailHasReserve (x.cast same) := by
  subst π'
  exact hx

theorem coefTailAdd_hasReserve (x y : CoefTail C D p π) (hx : CoefTailHasReserve x) (hy : CoefTailHasReserve y) :
    CoefTailHasReserve (x.add y) := by
  obtain ⟨dx, hx⟩ := hx
  obtain ⟨dy, hy⟩ := hy
  exact ⟨_, sumTail_reserveTransport x.tail y.tail dx dy hx hy⟩

theorem coefTailMul_hasReserve (x : CoefTail C D p π) (y : CoefTail C D p π')
    (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l) (control : TailProductControl x.tail y.tail)
    (hx : CoefTailHasReserve x) (hy : CoefTailHasReserve y) : CoefTailHasReserve (x.mul y hπ hπ' control) := by
  obtain ⟨dx, hx⟩ := hx
  obtain ⟨dy, hy⟩ := hy
  exact ⟨_, productTail_reserveTransport x.tail y.tail hπ hπ' control dx dy hx hy⟩

theorem coefTailSum_hasReserve (xs : List (CoefTail C D p π))
    (paid : ∀ x ∈ xs, CoefTailHasReserve x) : CoefTailHasReserve (CoefTail.sum xs) := by
  induction xs with
  | nil => exact coefTailZero_hasReserve
  | cons x xs ih =>
    exact coefTailAdd_hasReserve x (CoefTail.sum xs) (paid x List.mem_cons_self)
      (ih fun y hy => paid y (List.mem_cons_of_mem x hy))

theorem tailSeriesAdd_hasReserve (x y : TailSeries C D i hi) (hx : TailSeriesHasReserve x)
    (hy : TailSeriesHasReserve y) : TailSeriesHasReserve (TailSeries.add x y) :=
  fun a => coefTailAdd_hasReserve (x.coef a) (y.coef a) (hx a) (hy a)

theorem tailSeriesMul_hasReserve (x y : TailSeries C D i hi) (control : x.ProductControl y)
    (hx : TailSeriesHasReserve x) (hy : TailSeriesHasReserve y) :
    TailSeriesHasReserve (TailSeries.mul x y control) := by
  intro a
  dsimp only [TailSeries.mul]
  apply coefTailSum_hasReserve
  intro z hz
  rcases List.mem_map.mp hz with ⟨q, _, rfl⟩
  apply coefTailCast_hasReserve
  apply coefTailMul_hasReserve
  · exact hx q.1.1
  · exact hy q.1.2

#print axioms sumTail_reserveTransport
#print axioms tailSeriesMul_hasReserve

end Hilbert16.CleanRoom
