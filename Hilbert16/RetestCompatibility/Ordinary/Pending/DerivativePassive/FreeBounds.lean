import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FreeOwningDerivatives
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.FreeEvaluation
/-! # Free-node derivative symbols with a retained atlas -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive.FreeSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem freeTail_root_value {C : PacketCore Tag F n b}
    (slot : ComplexDerivativeSlot (n + k)) (l : Fin k)
    {W : PacketRequest m n k b} {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign (F.freeNode l)).domain) :
    (owningDerivativeEvaluation E sign (F.freeNode l) slot).jet word z =
      if word = [] then freeSymbolValue slot l else 0 := by
  classical
  obtain ⟨_U, room, _hU, hzU, _htag, hloc⟩ :=
    (owningDerivativeEvaluation E sign (F.freeNode l) slot).locally_represented z hz
  have hmem := hloc z ⟨hzU, hz⟩
  rw [hmem.2 word]
  unfold owningDerivativeFunction
  cases word with
  | nil =>
    rw [ite_eq_left rfl]
    simpa [complexIndependentJet, freeSymbolValue] using
      free_owningDerivativeValue l room slot (T.input z) hmem.1
  | cons s rest =>
    rw [ite_eq_right (List.cons_ne_nil s rest)]
    exact free_symbol_higher_jet l room slot (s :: rest) (List.cons_ne_nil s rest)
      (T.input z) hmem.1

theorem freeTail_jet_eq {C : PacketCore Tag F n b} {i : Fin m}
    (slot : ComplexDerivativeSlot (n + k)) (l : Fin k) (hl : F.freeNode l = i)
    (V : FreeSymbolAtlas C i slot (freeSymbolValue slot l))
    (R W : PacketRequest m n k b) (T : PacketTest F n b W) (E : PacketEvaluation C T)
    (back : R.backstep ≤ W.backstep)
    (sign : Bool) (β : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : β = ⟨i.castSucc, 0⟩ → z ∈ (T.geometry.room sign i).domain) :
    ((freeTailEval slot l V R W T E back).raw sign β).jet word z =
      if β = ⟨i.castSucc, 0⟩ then (if word = [] then freeSymbolValue slot l else 0)
      else (if word = [] then (if β.2 = 0 then freeSymbolValue slot l else 0) else 0) := by
  classical
  by_cases hβ : β = ⟨i.castSucc, 0⟩
  · subst hβ
    rw [ite_eq_left rfl]
    have hz' : z ∈ (T.geometry.room sign i).domain := hz rfl
    rw [(freeTailEval_spec slot l V R W T E back).2.1 sign word z hz']
    have hzF : z ∈ (T.geometry.room sign (F.freeNode l)).domain := by simpa [hl] using hz'
    have hjet := freeTail_root_value slot l E sign word hzF
    rw [hl] at hjet
    exact hjet
  · rw [ite_eq_right hβ]
    exact ((freeTailEval_spec slot l V R W T E back).2.2 sign β hβ).2 word z

theorem freeTail_room_mem_domain {C : PacketCore Tag F n b} {i : Fin m}
    (slot : ComplexDerivativeSlot (n + k)) (l : Fin k)
    (V : FreeSymbolAtlas C i slot (freeSymbolValue slot l))
    (R W : PacketRequest m n k b) (T : PacketTest F n b W) (E : PacketEvaluation C T)
    (back : R.backstep ≤ W.backstep)
    (sign : Bool) (j : Fin m) (α : Space j.val) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) :
    z ∈ (freeTailEval slot l V R W T E back).domain sign ⟨j.castSucc, α⟩ := by
  classical
  by_cases hroot : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨i.castSucc, 0⟩
  · obtain ⟨hjf, hα⟩ := Sigma.mk.inj_iff.mp hroot
    have hj : j = i := Fin.castSucc_injective m hjf
    subst hj
    have hα' : α = 0 := eq_of_heq hα
    subst hα'
    rw [(freeTailEval_spec slot l V R W T E back).1 sign]
    exact hz
  · rw [((freeTailEval_spec slot l V R W T E back).2.2 sign _ hroot).1]
    trivial

theorem freeTail_logPlusNorm_zero {C : PacketCore Tag F n b} {i : Fin m}
    (slot : ComplexDerivativeSlot (n + k)) (l : Fin k) (hl : F.freeNode l = i)
    (V : FreeSymbolAtlas C i slot (freeSymbolValue slot l))
    (R W : PacketRequest m n k b) (T : PacketTest F n b W) (E : PacketEvaluation C T)
    (back : R.backstep ≤ W.backstep)
    (sign : Bool) (β : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (freeTailEval slot l V R W T E back).domain sign β) :
    logPlusNorm (((freeTailEval slot l V R W T E back).raw sign β).jet word z) = 0 := by
  classical
  have hdom : β = ⟨i.castSucc, 0⟩ → z ∈ (T.geometry.room sign i).domain := by
    intro hβ
    rw [hβ] at hz
    rw [(freeTailEval_spec slot l V R W T E back).1 sign] at hz
    exact hz
  have hj := freeTail_jet_eq slot l hl V R W T E back sign β word (z := z) hdom
  rw [hj]
  by_cases hβ : β = ⟨i.castSucc, 0⟩
  · rw [ite_eq_left hβ]
    by_cases hw : word = []
    · rw [ite_eq_left hw]
      exact logPlusNorm_of_norm_le_one (norm_freeSymbolValue_le_one slot l)
    · rw [ite_eq_right hw]
      exact logPlusNorm_of_norm_le_one (by simp)
  · rw [ite_eq_right hβ]
    by_cases hw : word = []
    · rw [ite_eq_left hw]
      by_cases hzero : β.2 = 0
      · rw [ite_eq_left hzero]
        exact logPlusNorm_of_norm_le_one (norm_freeSymbolValue_le_one slot l)
      · rw [ite_eq_right hzero]
        exact logPlusNorm_of_norm_le_one (by simp)
    · rw [ite_eq_right hw]
      exact logPlusNorm_of_norm_le_one (by simp)

theorem freeTail_bound_scale {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) {z : ℂ}
    (hz : logPlusNorm z = 0) : logPlusNorm z ≤ c * s := by
  rw [hz]
  exact mul_nonneg hc hs

theorem freeTail_bound_entering {c s e : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (he : 0 ≤ e)
    {z : ℂ} (hz : logPlusNorm z = 0) : logPlusNorm z ≤ c * s + c * e := by
  rw [hz]
  exact add_nonneg (mul_nonneg hc hs) (mul_nonneg hc he)

theorem freeTail_defect_zero {C : PacketCore Tag F n b} {i : Fin m}
    (slot : ComplexDerivativeSlot (n + k)) (l : Fin k) (hl : F.freeNode l = i)
    (V : FreeSymbolAtlas C i slot (freeSymbolValue slot l))
    (R W : PacketRequest m n k b) (T : PacketTest F n b W) (E : PacketEvaluation C T)
    (back : R.backstep ≤ W.backstep)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k)) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) :
    liftedDefect ((freeTailEval slot l V R W T E back).raw sign ⟨j.castSucc, α⟩) word direction z = 0 := by
  classical
  by_cases hroot : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨i.castSucc, 0⟩
  · obtain ⟨hjf, hα⟩ := Sigma.mk.inj_iff.mp hroot
    have hj : j = i := Fin.castSucc_injective m hjf
    subst hj
    have hα' : α = 0 := eq_of_heq hα
    subst hα'
    cases direction with
    | independent idx =>
      have h1 := freeTail_jet_eq slot l hl V R W T E back sign ⟨j.castSucc, 0⟩
        ((idx, true) :: word) (fun _ => hz)
      have h2 := freeTail_jet_eq slot l hl V R W T E back sign ⟨j.castSucc, 0⟩
        ((idx, false) :: word) (fun _ => hz)
      simp only [liftedDefect]
      rw [h1, h2, ite_eq_left rfl, ite_eq_right (List.cons_ne_nil _ _),
        ite_eq_left rfl, ite_eq_right (List.cons_ne_nil _ _)]
      simp
    | path =>
      let c : ℂ := if word = [] then freeSymbolValue slot l else 0
      have hpoint : ∀ w ∈ (T.geometry.room sign j).domain,
          ((freeTailEval slot l V R W T E back).raw sign ⟨j.castSucc, 0⟩).jet word w = c := by
        intro w hw
        have h := freeTail_jet_eq slot l hl V R W T E back sign ⟨j.castSucc, 0⟩ word (fun _ => hw)
        simpa [c, ite_eq_left rfl] using h
      have hopen := free_bandRoom_domain_isOpen (T.geometry.room sign j)
      have heq : ((freeTailEval slot l V R W T E back).raw sign ⟨j.castSucc, 0⟩).jet word =ᶠ[nhds z]
          fun _ => c := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        exact hpoint w hw
      simp only [liftedDefect]
      rw [Filter.EventuallyEq.fderiv_eq heq, fderiv_const_apply]
      simp
  · cases direction with
    | independent idx =>
      have spec := (freeTailEval_spec slot l V R W T E back).2.2 sign ⟨j.castSucc, α⟩ hroot
      have h1 := spec.2 ((idx, true) :: word) z
      have h2 := spec.2 ((idx, false) :: word) z
      simp [liftedDefect, h1, h2]
    | path =>
      let c : ℂ := if word = [] then
        (if (⟨j.castSucc, α⟩ : PacketLabel m).2 = 0 then freeSymbolValue slot l else 0) else 0
      have heq : ((freeTailEval slot l V R W T E back).raw sign ⟨j.castSucc, α⟩).jet word = fun _ => c := by
        funext w
        have spec := (freeTailEval_spec slot l V R W T E back).2.2 sign ⟨j.castSucc, α⟩ hroot
        simpa [c] using spec.2 word w
      simp only [liftedDefect]
      rw [heq, fderiv_const_apply]
      simp

/-- At the same backstep, forgetting demands preserves the domains of the free symbol tail's
evaluation. Source: 04-calculus.tex:93–109,101–127,356–363. -/
theorem freeTailEval_weaken {C : PacketCore Tag F n b} {i : Fin m}
    (slot : ComplexDerivativeSlot (n + k)) (l : Fin k)
    (V : FreeSymbolAtlas C i slot (freeSymbolValue slot l))
    (R W W' : PacketRequest m n k b) (h : W.Refines W') (hB : W.backstep = W'.backstep) (T : PacketTest F n b W')
    (E : PacketEvaluation C T) (back : R.backstep ≤ W.backstep) :
    (freeTailEval slot l V R W (T.weaken h) (E.weaken h) back).domain =
      (freeTailEval slot l V R W' T E (back.trans h.2.2.2.2.2.2.2.2.2.2.1)).domain := by
  classical
  funext sign α
  by_cases hroot : α = ⟨i.castSucc, 0⟩
  · subst α
    rw [(freeTailEval_spec slot l V R W (T.weaken h) (E.weaken h) back).1 sign,
      (freeTailEval_spec slot l V R W' T E (back.trans h.2.2.2.2.2.2.2.2.2.2.1)).1 sign, T.weaken_room_of_backstep h hB]
  · rw [((freeTailEval_spec slot l V R W (T.weaken h) (E.weaken h) back).2.2 sign α hroot).1,
      ((freeTailEval_spec slot l V R W' T E (back.trans h.2.2.2.2.2.2.2.2.2.2.1)).2.2 sign α hroot).1]


end Hilbert16.RetestCompatibility.DerivativePassive.FreeSymbols
