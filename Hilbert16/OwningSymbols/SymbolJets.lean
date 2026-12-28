import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.DisplayedPointGrowth
import Hilbert16.ExponentialMonomial.ExpLinear
import Hilbert16.ExponentialMonomial.ScaleJets
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorRoomPoint
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-!
# Pointwise jets of an owning symbol

The owning symbol `D log W_i = -D Z_{i,i}` is one more independent derivative of
the current scale `Z_{i,i}`. On a common room the jets of the current scales are
bounded through the triangular flag equations by a power of the background jet
bound and the scale moduli. Below the side of band `i`, past the family's growth
threshold, the later scales have modulus at most `exp (Re Z_{i,i} + 1)`; hence
the logarithmic size of a symbol jet is a fixed multiple of the logarithmic
background jet bound plus `Re Z_{i,i}`.
Source: 03-separation.tex:93–103; 04-calculus.tex:101–109,356–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem complexIndependentJet_neg' {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (f : ComplexSpace d → ℂ) :
    complexIndependentJet w (fun x => -f x) = fun x => -complexIndependentJet w f x := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    obtain ⟨j, im⟩ := s
    funext x
    show fderiv ℝ (complexIndependentJet w (fun x => -f x)) x _ =
      -fderiv ℝ (complexIndependentJet w f) x _
    rw [ih]
    have h : (fun x => -complexIndependentJet w f x) = -(complexIndependentJet w f) := rfl
    rw [h, fderiv_neg]
    rfl

theorem complexIndependentJet_append' {d : ℕ} (u w : List (ComplexDerivativeSlot d))
    (g : ComplexSpace d → ℂ) (x : ComplexSpace d) :
    complexIndependentJet u (complexIndependentJet w g) x =
      complexIndependentJet (u ++ w) g x := by
  induction u generalizing x with
  | nil => rfl
  | cons s u ih =>
    obtain ⟨j, im⟩ := s
    show fderiv ℝ (complexIndependentJet u (complexIndependentJet w g)) x _ =
      fderiv ℝ (complexIndependentJet (u ++ w) g) x _
    have hfun : complexIndependentJet u (complexIndependentJet w g) =
        complexIndependentJet (u ++ w) g := funext ih
    rw [hfun]

theorem scaleJetConst_mono (F : FlagSignature m k) {N N' : ℕ} (h : N ≤ N') :
    scaleJetConst F N ≤ scaleJetConst F N' := by
  unfold scaleJetConst
  have hf : (N.factorial : ℝ) ≤ N'.factorial := by exact_mod_cast Nat.factorial_le h
  have hp : (2 : ℝ) ^ N ≤ 2 ^ N' := pow_le_pow_right₀ (by norm_num) h
  have hc : 0 ≤ 1 + ∑ i, ∑ l, |F.coefficient i l| := by positivity
  have := mul_le_mul_of_nonneg_right hp hc
  linarith

theorem enteringExceptional_nonneg' (P : FreePath F) (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs
  · exact P.exceptional_nonnegative _
  · exact le_rfl

/-- The constant of the symbol jet bound for words of length at most `N`. -/
def symbolJetConst (F : FlagSignature m k) (N : ℕ) : ℝ :=
  (2 * ((N : ℝ) + 2)) ^ m

theorem symbolJetConst_one_le (F : FlagSignature m k) (N : ℕ) : 1 ≤ symbolJetConst F N := by
  unfold symbolJetConst
  apply one_le_pow₀
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

/-- Logarithmic size of a jet of the owning symbol at a point of its band, from a logarithmic
bound `G` of the background jets along the sublists of the extended word and a bound
`exp Y` of the moduli of the current scales from its band on.
Source: 04-calculus.tex:101–109,356–390. -/
theorem owningSymbol_logPlusNorm_core {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) (i : Fin m)
    (slot : ComplexDerivativeSlot (n + k))
    (w : List (ComplexDerivativeSlot (n + k))) (N : ℕ) (hN : w.length ≤ N) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign i).domain) {G Y : ℝ} (hG : 0 ≤ G) (hY : 0 ≤ Y)
    (hbg : ∀ l v, v.Sublist (w ++ [slot]) →
      logPlusNorm ((E.backgroundRaw l sign ⟨i.castSucc, 0⟩).jet v z) ≤ G)
    (hscale : ∀ l, i ≤ l → ‖(T.geometry.determination sign i).scale l z‖ ≤ Real.exp Y) :
    logPlusNorm ((owningDerivativeEvaluation E sign i slot).jet w z) ≤
      symbolJetConst F N * (Real.log (scaleJetConst F (N + 1)) + G + Y) := by
  obtain ⟨W, room, -, hzW, htag, hcov⟩ := owningDerivative_local_coverage E sign i slot z hz
  have hx : T.input z ∈ room.domain := hcov z ⟨hzW, hz⟩
  have hlift : room.lift = E.lift sign i := htag
  let Rm := currentTaylorRoom room (0 : Space m)
  have hxR : T.input z ∈ Rm.room.domain := hx
  have hjet : (owningDerivativeEvaluation E sign i slot).jet w z =
      -complexIndependentJet (w ++ [slot]) (room.scaleValue i) (T.input z) := by
    rw [liftedEvaluation_jet_eq_rep (owningDerivativeEvaluation E sign i slot) hz room
      htag hx w]
    show complexIndependentJet w (fun x => -complexIndependentJet [slot] (room.scaleValue i) x)
      (T.input z) = _
    rw [complexIndependentJet_neg']
    show -complexIndependentJet w (complexIndependentJet [slot] (room.scaleValue i))
      (T.input z) = _
    rw [complexIndependentJet_append']
  have hG1 : 1 ≤ Real.exp G := Real.one_le_exp hG
  have hY1 : 1 ≤ Real.exp Y := Real.one_le_exp hY
  have hB : ∀ l, i ≤ l → SubJetBound (fun y => (C.background sign i l).value (room.background l) y)
      (T.input z) (w ++ [slot]) (Real.exp G) := by
    intro l _ v hv
    have h1 := Rm.background_jet_at E hlift hz hxR l v
    rw [show (fun y => (C.background sign i l).value (room.background l) y) =
      (C.background sign i l).value (Rm.room.background l) from rfl, h1,
      ← E.background_zero_value l sign i v z hz]
    exact norm_le_exp_of_logPlusNorm (hbg l v hv)
  have hval : ∀ l, i ≤ l → ‖room.scaleValue l (T.input z)‖ ≤ Real.exp Y := by
    intro l hl
    rw [show room.scaleValue l (T.input z) = Rm.room.scaleValue l (T.input z)
      from rfl, Rm.scaleValue_at E hlift hz hxR l]
    exact hscale l hl
  have hS := currentRoom_scale_subJetBound room hx (w ++ [slot]) hG1 hY1 i hB hval i le_rfl
    (w ++ [slot]) (List.Sublist.refl _)
  set κ := scaleJetConst F (w ++ [slot]).length
  have hκ1 : 1 ≤ κ := one_le_scaleJetConst F _
  set Λ := κ * Real.exp G * Real.exp Y with hΛ
  have hΛ1 : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hκ1 hG1) hY1
  have hlen : (w ++ [slot]).length = w.length + 1 := by simp
  set e := (2 * ((w ++ [slot]).length + 1)) ^ (m - i.val) with he
  have hpow1 : 1 ≤ Λ ^ e := one_le_pow₀ hΛ1
  have hnorm : ‖(owningDerivativeEvaluation E sign i slot).jet w z‖ ≤ Λ ^ e := by
    rw [hjet, norm_neg]
    exact hS
  have hlog : logPlusNorm ((owningDerivativeEvaluation E sign i slot).jet w z) ≤
      (e : ℝ) * Real.log Λ := by
    unfold logPlusNorm
    have hmax : max 1 ‖(owningDerivativeEvaluation E sign i slot).jet w z‖ ≤ Λ ^ e :=
      max_le hpow1 hnorm
    calc _ ≤ Real.log (Λ ^ e) := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
      _ = (e : ℝ) * Real.log Λ := by rw [Real.log_pow]
  have hlogΛ : Real.log Λ = Real.log κ + G + Y := by
    rw [hΛ, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity)
      (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  have hκle : Real.log κ ≤ Real.log (scaleJetConst F (N + 1)) :=
    Real.log_le_log (by linarith) (scaleJetConst_mono F (by rw [hlen]; omega))
  have hκ0 : 0 ≤ Real.log κ := Real.log_nonneg hκ1
  have he_le : (e : ℝ) ≤ symbolJetConst F N := by
    unfold symbolJetConst
    rw [he, hlen]
    push_cast
    have hb : (1 : ℝ) ≤ 2 * ((w.length : ℝ) + 1 + 1) := by
      have : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
      linarith
    calc (2 * ((w.length : ℝ) + 1 + 1)) ^ (m - i.val) ≤ (2 * ((w.length : ℝ) + 1 + 1)) ^ m :=
          pow_le_pow_right₀ hb (Nat.sub_le _ _)
      _ ≤ (2 * ((N : ℝ) + 2)) ^ m := by
          apply pow_le_pow_left₀ (by positivity)
          have : (w.length : ℝ) ≤ N := by exact_mod_cast hN
          linarith
  have hinner : 0 ≤ Real.log κ + G + Y := by linarith
  calc _ ≤ (e : ℝ) * Real.log Λ := hlog
    _ = (e : ℝ) * (Real.log κ + G + Y) := by rw [hlogΛ]
    _ ≤ symbolJetConst F N * (Real.log κ + G + Y) :=
        mul_le_mul_of_nonneg_right he_le hinner
    _ ≤ symbolJetConst F N * (Real.log (scaleJetConst F (N + 1)) + G + Y) := by
        apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (symbolJetConst_one_le F N))
        linarith

/-- Logarithmic size of a jet of the owning symbol below the side of its band, past the
family's growth threshold, from a logarithmic bound `G` of the background jets along the
sublists of the extended word. Source: 04-calculus.tex:101–109,356–390. -/
theorem owningSymbol_logPlusNorm_le {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} (A : ControlledPacketTests F b R ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (a : ι) (sign : Bool) (i : Fin m) (slot : ComplexDerivativeSlot (n + k))
    (w : List (ComplexDerivativeSlot (n + k))) (N : ℕ) (hN : w.length ≤ N) {z : ℂ}
    (hz : z ∈ ((A.test a).geometry.room sign i).belowSide)
    (hr : (displayedGrowthThreshold A).Ready (A.test a).path z.re) {G : ℝ} (hG : 0 ≤ G)
    (hbg : ∀ l v, v.Sublist (w ++ [slot]) →
      logPlusNorm (((E a).backgroundRaw l sign ⟨i.castSucc, 0⟩).jet v z) ≤ G) :
    logPlusNorm ((owningDerivativeEvaluation (E a) sign i slot).jet w z) ≤
      symbolJetConst F N * (Real.log (scaleJetConst F (N + 1)) + G +
        (((A.test a).geometry.determination sign i).scale i z).re + 1) := by
  obtain ⟨hone, -, hscale⟩ := displayedGrowth_point A a hz hr
  have h := owningSymbol_logPlusNorm_core (E a) sign i slot w N hN hz.1 hG (by linarith) hbg hscale
  calc _ ≤ _ := h
    _ = _ := by ring

end Hilbert16.OwningSymbols
