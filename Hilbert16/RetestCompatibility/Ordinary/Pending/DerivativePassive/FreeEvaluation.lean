import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.FreeCore
import Hilbert16.OwningSymbols.Pending.FreeTailEvaluation
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.TailWindow
import Hilbert16.Retest.PrefixSupport
/-! # Free-node derivative symbols with a retained atlas -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive.FreeSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem free_bandRoom_domain_isOpen {sign : Bool} (B : BandRoom sign) : IsOpen B.domain := by
  have hre : Continuous fun z : ℂ => z.re := Complex.continuous_re
  have hheight : Continuous fun z : ℂ => signedHeight sign z :=
    continuous_const.mul Complex.continuous_im
  have hlower : Continuous fun z : ℂ => B.lower z.re := B.continuous_lower.comp hre
  have hupper : Continuous fun z : ℂ => B.upper z.re := B.continuous_upper.comp hre
  have hset : B.domain =
      {z : ℂ | B.start < z.re} ∩
        ({z | B.lower z.re < signedHeight sign z} ∩
          {z | signedHeight sign z < B.upper z.re}) := by
    ext z
    simp [BandRoom.domain]
  rw [hset]
  exact (isOpen_lt continuous_const hre).inter
    ((isOpen_lt hlower hheight).inter (isOpen_lt hheight hupper))

theorem freeTail_scale_nonneg {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) :
    0 ≤ ((T.geometry.determination sign j).scale j z).re := by
  have href := T.geometry.reference_positive sign j j z.re hz.1
  have hpositive : 0 < T.path.scale j z.re /
      (1 + T.path.referenceLog j z.re) ^ T.geometry.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact le_of_lt (hpositive.trans_le (T.geometry.retained_buffer sign j j z le_rfl hz))

theorem freeTail_entering_nonneg {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split
  · unfold FreePath.exceptional
    split
    · simp
    · rename_i x hx
      have hx' : 0 < x := P.uncapped_positive _ x hx
      exact Real.log_nonneg (by linarith)
  · exact le_rfl

theorem norm_freeSymbolValue_le_one (slot : ComplexDerivativeSlot (n + k)) (l : Fin k) :
    ‖freeSymbolValue slot l‖ ≤ 1 := by
  unfold freeSymbolValue
  rw [norm_neg, Pi.single_apply]
  split_ifs with _ him
  · simp [Complex.norm_I]
  · simp
  · simp

theorem logPlusNorm_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : logPlusNorm z = 0 := by
  rw [logPlusNorm, max_eq_left hz, Real.log_one]

theorem freeTail_exponent_zero (j : Fin m) :
    exponentCoordinates m (0 : Retest.FlagExponent m) j = 0 := by
  have hcoord : exponentCoordinates m (0 : Retest.FlagExponent m) = (0 : Space m) := by
    simpa [exponentOfCoordinates_zero] using exponentCoordinates_ofCoordinates m (0 : Space m)
  exact (congr_fun hcoord j).trans (Pi.zero_apply j)

theorem freeTail_prefix {i : Fin m} {R : PacketRequest m n k b}
    (hR : PrefixTailRequest i 0 R) : PrefixTailRequest i 0 (tailRequested i 0 R) := by
  classical
  refine ⟨?_, fun t ht => hR.2 t ht⟩
  intro sign α hα
  have hmem : sign = true ∧ α = ⟨i.castSucc, 0⟩ ∨ sign = false ∧ α = ⟨i.castSucc, 0⟩ ∨
      (sign, α) ∈ R.labels := by
    simpa [tailRequested, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] using hα
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hmem
  · simp [Fin.val_castSucc]
  · simp [Fin.val_castSucc]
  · exact hR.1 sign α hmem

theorem freeTail_refines_self (i : Fin m) (R : PacketRequest m n k b) :
    (tailRequested i 0 R).Refines (tailRequested i 0 R) :=
  ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h,
    subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩

theorem freeTail_loose (i : Fin m) (R : PacketRequest m n k b) :
    RequestControlsLoose (tailRequested i 0 R) R where
  retainedJoins := rfl
  derivatives := subset_rfl
  minimumSideWeight := rfl
  maximumJoinEpsilon := rfl
  normalizations := rfl
  jetOrder := le_rfl
  taylorOrder := le_rfl
  backstep := rfl
  angularBufferPowers := rfl
  safeIntervalLength := rfl
  collarWindowConstant := rfl

theorem freeTail_raise (i : Fin m) (R : PacketRequest m n k b) (W : ℝ) :
    tailRequested i 0 (R.raiseSideWeight W) = (tailRequested i 0 R).raiseSideWeight W := rfl

theorem freeTail_growthExtension {i : Fin m} {L R : PacketRequest m n k b}
    (h : L.GrowthExtension R) :
    (tailRequested i 0 L).GrowthExtension (tailRequested i 0 R) := by
  rcases h.refines with ⟨hlab, hjoin, hder, huse, hside, heps, htr, hnorm, hjet, htay, hback, hsm, hlg⟩
  exact {
    refines := ⟨Finset.union_subset_union hlab subset_rfl, hjoin, hder, huse, hside, heps, htr,
      hnorm, hjet, htay, hback, hsm, hlg⟩
    retainedJoins := h.retainedJoins
    derivatives := h.derivatives
    maximumJoinEpsilon := h.maximumJoinEpsilon
    normalizations := h.normalizations
    jetOrder := h.jetOrder
    taylorOrder := h.taylorOrder
    backstep := h.backstep
    angularBufferPowers := h.angularBufferPowers
    safeIntervalLength := h.safeIntervalLength
    collarWindowConstant := h.collarWindowConstant }

theorem freeTail_constant_formula {C : PacketCore Tag F n b}
    (g : LiftedFunction Tag (n + k)) (c : ℂ) (hv : ∀ r x, g.value r x = c) :
    LocalPacketFormula C g (PacketFormula.constant c) := by
  refine ⟨?_⟩
  intro r x hx
  refine ⟨g.domain r, fun _ _ => 0, g.domain_open r, hx, subset_rfl, ?_, ?_, ?_⟩
  · intro a ha
    simp [PacketFormula.atoms] at ha
  · intro y _
    simp [PacketFormula.RegularAt]
  · intro y _
    simpa [PacketFormula.eval] using hv r y

noncomputable def freeTailEval {C : PacketCore Tag F n b} {i : Fin m}
    (slot : ComplexDerivativeSlot (n + k)) (l : Fin k)
    (V : FreeSymbolAtlas C i slot (freeSymbolValue slot l))
    (R W : PacketRequest m n k b) (T : PacketTest F n b W) (E : PacketEvaluation C T)
    (back : R.backstep ≤ W.backstep) :
    TailEvalOn (tailRequested i 0 R) V.atlas E :=
  (freeTailEvaluation_exists V (tailRequested i 0 R) E (T.tailRoom_of_backstep back)).choose

theorem freeTailEval_spec {C : PacketCore Tag F n b} {i : Fin m}
    (slot : ComplexDerivativeSlot (n + k)) (l : Fin k)
    (V : FreeSymbolAtlas C i slot (freeSymbolValue slot l))
    (R W : PacketRequest m n k b) (T : PacketTest F n b W) (E : PacketEvaluation C T)
    (back : R.backstep ≤ W.backstep) :
    (∀ sign, (freeTailEval slot l V R W T E back).domain sign ⟨i.castSucc, 0⟩ =
      (T.geometry.room sign i).domain) ∧
    (∀ sign word z, z ∈ (T.geometry.room sign i).domain →
      ((freeTailEval slot l V R W T E back).raw sign ⟨i.castSucc, 0⟩).jet word z =
        (owningDerivativeEvaluation E sign i slot).jet word z) ∧
    (∀ sign (α : PacketLabel m), α ≠ ⟨i.castSucc, 0⟩ →
      (freeTailEval slot l V R W T E back).domain sign α = Set.univ ∧ ∀ word z,
        ((freeTailEval slot l V R W T E back).raw sign α).jet word z =
          if word = [] then (if α.2 = 0 then freeSymbolValue slot l else 0) else 0) :=
  (freeTailEvaluation_exists V (tailRequested i 0 R) E (T.tailRoom_of_backstep back)).choose_spec


end Hilbert16.RetestCompatibility.DerivativePassive.FreeSymbols
