import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.ExponentialMonomial.ScaleJets
import Hilbert16.ExponentialMonomial.ScaleModulus
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRoomPoint
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-!
# Growth of the slot derivative of the owning scale

Source: 04-calculus.tex:356–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.PacketCalculus.SourceAlgebra

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem complexIndependentJet_append {d : ℕ} (u w : List (ComplexDerivativeSlot d))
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

private theorem scaleJetConst_mono (F : FlagSignature m k) {N N' : ℕ} (h : N ≤ N') :
    scaleJetConst F N ≤ scaleJetConst F N' := by
  unfold scaleJetConst
  have hf : (N.factorial : ℝ) ≤ N'.factorial := by exact_mod_cast Nat.factorial_le h
  have hp : (2 : ℝ) ^ N ≤ 2 ^ N' := pow_le_pow_right₀ (by norm_num) h
  have hc : 0 ≤ 1 + ∑ i, ∑ l, |F.coefficient i l| := by positivity
  have := mul_le_mul_of_nonneg_right hp hc
  linarith

/-- At a band-room point, jets of the slot derivative of `exp ∘ repValue` of the band
logarithm are the jets of the room's scale along the word extended by that slot. -/
private theorem scaleSlotJet_eq_scaleWord {C : PacketCore Tag F n b} {sign : Bool} {i : Fin m}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketEvaluation C T)
    (slot : ComplexDerivativeSlot (n + k)) {z : ℂ}
    (room : CurrentRoom C sign i) (hx : T.input z ∈ room.domain)
    (hlift : room.lift = E.lift sign i) (w : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet w (scaleSlotJet C sign i (E.lift sign i) (T.input z) slot)
        (T.input z) =
      complexIndependentJet (w ++ [slot]) (room.scaleValue i) (T.input z) := by
  classical
  let x := T.input z
  have hne : Nonempty (RepresentativeAt (C.logarithm sign i i) (E.lift sign i) x) :=
    ⟨⟨room.logarithm i, ((room.mem_domain x).mp hx).1 i, (room.logarithm_lift i).trans hlift⟩⟩
  have hrep : repValue (C.logarithm sign i i) (E.lift sign i) x =
      (C.logarithm sign i i).value hne.some.representative := by
    simp only [repValue, dite_eq_left hne]
  have hover : (C.logarithm sign i i).value hne.some.representative =ᶠ[nhds x]
      (C.logarithm sign i i).value (room.logarithm i) := by
    filter_upwards [
      ((C.logarithm sign i i).domain_open _).mem_nhds hne.some.contains,
      ((C.logarithm sign i i).domain_open _).mem_nhds (((room.mem_domain x).mp hx).1 i)
    ] with y hy1 hy2
    exact (C.logarithm sign i i).overlap _ _
      (hne.some.same_lift.trans ((room.logarithm_lift i).trans hlift).symm) ⟨hy1, hy2⟩
  have hexp : (fun y => Complex.exp (repValue (C.logarithm sign i i) (E.lift sign i) x y)) =ᶠ[nhds x]
      room.scaleValue i := by
    have hleft : (fun y => Complex.exp (repValue (C.logarithm sign i i) (E.lift sign i) x y)) =
        fun y => Complex.exp ((C.logarithm sign i i).value hne.some.representative y) := by
      funext y; rw [hrep]
    rw [hleft]
    have hright : (fun y => Complex.exp
        ((C.logarithm sign i i).value (room.logarithm i) y)) = room.scaleValue i := rfl
    rw [← hright]
    filter_upwards [hover] with y hy
    exact congr_arg Complex.exp hy
  have happ : complexIndependentJet w (scaleSlotJet C sign i (E.lift sign i) x slot) x =
      complexIndependentJet (w ++ [slot])
        (fun y => Complex.exp (repValue (C.logarithm sign i i) (E.lift sign i) x y)) x := by
    have hfun : scaleSlotJet C sign i (E.lift sign i) x slot =
        complexIndependentJet [slot]
          (fun y => Complex.exp (repValue (C.logarithm sign i i) (E.lift sign i) x y)) := by
      funext y; rfl
    rw [hfun]
    exact complexIndependentJet_append w [slot] _ x
  rw [happ]
  exact (complexIndependentJet_eventuallyEq hexp (w ++ [slot])).self_of_nhds

/- Proof sketch. `X = D Z_{i,i}` is a polynomial in the current scales `Z_{l,i}` (`l ≥ i`), the jets of the
backgrounds and the coordinate derivatives (triangular differentiation of the flag identities),
so its jets of order `N` at a ready fringe point are at most a constant times a power of
`(m+1) e^{f+1}` with `f` the reference logarithm (as in `transitionWeightJet_family_norm_le` /
`transitionWeightJet_family_small_loss`, PacketCalculus/Pending/PolySourceAlgebra.lean, which
bound the same scale polynomials), and a threshold on `f` (like `transitionWeightLossThreshold`)
makes that at most `e^{L Re Z_{i,i}}` (the scale polynomial is `e^{O(f)}` and `f ≤ L Re Z / p`
beyond the threshold). Background jets: `B.background_jets`.
Tools: as in the sketch; `Re Z ≥ 1` from `displayedGrowth_point`. -/
/-- The jets of `X = D Z_{i,i}` of order `N` grow at most like `exp(L Re Z_{i,i})`, for every
`L > 0`, on the fringe along every family with the packet's differentiated bounds. -/
theorem symbolScaleJet_growth (C : PacketCore Tag F n b) (i : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E) (N : ℕ) (L : ℝ) (hL : 0 < L)
    (hNW : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N + 1 → w ∈ W.derivatives) :
    FringeBound A E i (fun a sign z => scaleSlotJet C sign i ((E a).lift sign i)
      ((A.test a).input z) slot) N L := by
  classical
  obtain ⟨Kbg, hbgjets⟩ := B.background_jets
  -- One background constant, the longest scale-jet factor, and the degree
  -- `(2 * (N + 2)) ^ m` that dominates every word of length at most `N + 1`.
  let K0 : ℝ := max 1 Kbg
  let κ : ℝ := scaleJetConst F (N + 1)
  let D0 : ℝ := ((m : ℝ) + 1) * Real.exp 1
  let p : ℕ := (2 * (N + 2)) ^ m
  let K : ℝ := (κ * K0 * D0) ^ p
  let H : RateThreshold m :=
    { comparisons :=
        ((scaleModulusThreshold A).comparisons ++ B.threshold.comparisons) ++
          ((List.finRange m).map fun j =>
            (RateExpression.logarithm j, 5040 * A.commonBound * (p : ℝ) / L)) }
  refine ⟨K, H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact scaleModulusThreshold_expressions A e he
      · exact B.threshold_expressions e he
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
      obtain ⟨t, ht, heq⟩ := A.logarithm_comparisons j
      exact ⟨t, ht, heq.symm⟩
  · intro a sign z hz hready
    have hzBelow : z ∈ ((A.test a).geometry.room sign i).belowSide :=
      BandRoom.fringe_subset_belowSide _ hz.1
    have hzDom : z ∈ ((A.test a).geometry.room sign i).domain := hzBelow.1
    have hrScale : (scaleModulusThreshold A).Ready (A.test a).path z.re :=
      fun e he => hready e (List.mem_append_left _ (List.mem_append_left _ he))
    have hrB : B.threshold.Ready (A.test a).path z.re :=
      fun e he => hready e (List.mem_append_left _ (List.mem_append_right _ he))
    let f := (A.test a).path.referenceLog i z.re
    have hlog : 5040 * A.commonBound * (p : ℝ) / L ≤ f :=
      hready (.logarithm i, 5040 * A.commonBound * (p : ℝ) / L)
        (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
    have hlog' : 5040 * A.commonBound * (p : ℝ) ≤ L * f := by
      simpa only [mul_comm f L] using (div_le_iff₀ hL).mp hlog
    have hloss := belowSide_reference_loss_le (A.test a).geometry hzBelow
      (A.geometry_bound a) hL.le hlog'
    obtain ⟨room, hx, hlift, hlogv, hbgv⟩ := exists_band_room (E a) sign i hzDom
    obtain ⟨hscale, -⟩ := room_matches_determination (E a) sign i room hzDom hlogv hbgv
    let x := (A.test a).input z
    let M : ℝ := D0 * Real.exp f
    have hf1 : 1 < f := (A.test a).geometry.reference_positive sign i i z.re hzDom.1
    have hM1 : 1 ≤ M := by
      have hD : 1 ≤ D0 := by
        have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by
          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
          linarith
        exact one_le_mul_of_one_le_of_one_le hm (Real.one_le_exp (by norm_num))
      exact one_le_mul_of_one_le_of_one_le hD (Real.one_le_exp (le_of_lt (lt_trans zero_lt_one hf1)))
    have hval : ∀ l, i ≤ l → ‖room.scaleValue l x‖ ≤ M := by
      intro l hl
      rw [hscale l]
      let S : Finset (Fin m) := Finset.univ.filter (fun t : Fin m => i ≤ t)
      have hmem : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩
      have hterm :
          ‖((A.test a).geometry.determination sign i).scale l z‖ ≤
            ∑ t ∈ S, ‖((A.test a).geometry.determination sign i).scale t z‖ :=
        Finset.single_le_sum
          (f := fun t => ‖((A.test a).geometry.determination sign i).scale t z‖)
          (fun _ _ => norm_nonneg _) hmem
      have hsum := retained_scale_sum_exp_le A a sign i hzDom hrScale
      have hMeq : ((m : ℝ) + 1) * Real.exp 1 * Real.exp f = M := by
        simp only [M, D0]
      calc
        ‖((A.test a).geometry.determination sign i).scale l z‖ ≤
            ∑ t ∈ S, ‖((A.test a).geometry.determination sign i).scale t z‖ := hterm
        _ ≤ 1 + ∑ t ∈ S, ‖((A.test a).geometry.determination sign i).scale t z‖ :=
          le_add_of_nonneg_left zero_le_one
        _ ≤ ((m : ℝ) + 1) * Real.exp 1 * Real.exp f := by simpa only [S] using hsum
        _ = M := hMeq
    intro w hw
    have hℓ : (w ++ [slot]).length ≤ N + 1 := by
      simp only [List.length_append, List.length_singleton]
      omega
    have hBsub : ∀ l, i ≤ l →
        SubJetBound (fun y => (C.background sign i l).value (room.background l) y)
          x (w ++ [slot]) K0 := by
      intro l _ v hv
      have hvlen : v.length ≤ N + 1 := by
        have hlen := List.Sublist.length_le hv
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      have hjet := liftedEvaluation_jet_eq_rep ((E a).background sign i l) hzDom
        (room.background l)
        ((room.background_lift l).trans (hlift.trans ((E a).background_lift sign i l).symm))
        (((room.mem_domain x).mp hx).2 l) v
      have hnorm := hbgjets a sign i l v (hNW v hvlen) z hzBelow hrB
      rw [← hjet]
      exact hnorm.trans (le_max_right 1 Kbg)
    have hκle : scaleJetConst F (w ++ [slot]).length ≤ κ :=
      scaleJetConst_mono F hℓ
    let eNat : ℕ := (2 * ((w ++ [slot]).length + 1)) ^ (m - i.val)
    have he_le : eNat ≤ p := by
      have hbase : 2 * ((w ++ [slot]).length + 1) ≤ 2 * (N + 2) := by omega
      have hbase1 : 1 ≤ 2 * ((w ++ [slot]).length + 1) := by omega
      have hexp : m - i.val ≤ m := Nat.sub_le _ _
      have hpow : (2 * ((w ++ [slot]).length + 1)) ^ (m - i.val) ≤
          (2 * (N + 2)) ^ m :=
        calc
          (2 * ((w ++ [slot]).length + 1)) ^ (m - i.val) ≤
              (2 * ((w ++ [slot]).length + 1)) ^ m :=
            Nat.pow_le_pow_right hbase1 hexp
          _ ≤ (2 * (N + 2)) ^ m := Nat.pow_le_pow_left hbase _
      simpa only [eNat, p] using hpow
    have hS := currentRoom_scale_subJetBound room hx (w ++ [slot]) (le_max_left 1 Kbg) hM1
      i hBsub hval i le_rfl (w ++ [slot]) (List.Sublist.refl _)
    have hident := scaleSlotJet_eq_scaleWord (E a) slot room hx hlift w
    have hsmall0 : 0 ≤ scaleJetConst F (w ++ [slot]).length * K0 * M := by
      have hκ0 : 0 ≤ scaleJetConst F (w ++ [slot]).length :=
        le_trans zero_le_one (one_le_scaleJetConst _ _)
      have hK00 : 0 ≤ K0 := le_trans zero_le_one (le_max_left _ _)
      have hM0 : 0 ≤ M := le_trans zero_le_one hM1
      exact mul_nonneg (mul_nonneg hκ0 hK00) hM0
    have hbase_le : scaleJetConst F (w ++ [slot]).length * K0 * M ≤ κ * K0 * M := by
      have hK00 : 0 ≤ K0 := le_trans zero_le_one (le_max_left _ _)
      have hM0 : 0 ≤ M := le_trans zero_le_one hM1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκle hK00) hM0
    have hbig1 : 1 ≤ κ * K0 * M := by
      have hκ1 : 1 ≤ κ := one_le_scaleJetConst F (N + 1)
      have hK1 : 1 ≤ K0 := le_max_left _ _
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hκ1 hK1) hM1
    have hpow : (scaleJetConst F (w ++ [slot]).length * K0 * M) ^ eNat ≤
        (κ * K0 * M) ^ p :=
      calc
        _ ≤ (κ * K0 * M) ^ eNat := pow_le_pow_left₀ hsmall0 hbase_le _
        _ ≤ (κ * K0 * M) ^ p := pow_le_pow_right₀ hbig1 he_le
    have hpowEq : (κ * K0 * M) ^ p = K * Real.exp ((p : ℝ) * f) := by
      have hMeq : M = D0 * Real.exp f := rfl
      rw [hMeq]
      have hregroup : κ * K0 * (D0 * Real.exp f) = (κ * K0 * D0) * Real.exp f := by ring
      rw [hregroup, mul_pow, Real.exp_nat_mul]
    let S := (((A.test a).geometry.determination sign i).scale i z).re
    have hpf : (p : ℝ) * f ≤ L * S := by simpa only [S] using hloss
    have hexp_le : Real.exp ((p : ℝ) * f) ≤ Real.exp (L * S) := Real.exp_le_exp.mpr hpf
    have hK0 : 0 ≤ K := by
      have hfac : 0 ≤ κ * K0 * D0 := by
        have hκ0 : 0 ≤ κ := le_trans zero_le_one (one_le_scaleJetConst _ _)
        have h00 : 0 ≤ K0 := le_trans zero_le_one (le_max_left _ _)
        have hD0 : 0 ≤ D0 := by positivity
        exact mul_nonneg (mul_nonneg hκ0 h00) hD0
      exact pow_nonneg hfac _
    calc ‖complexIndependentJet w (scaleSlotJet C sign i ((E a).lift sign i) x slot) x‖
        = ‖complexIndependentJet (w ++ [slot]) (room.scaleValue i) x‖ := by rw [hident]
      _ ≤ (scaleJetConst F (w ++ [slot]).length * K0 * M) ^ eNat := by
          simpa only [K0] using hS
      _ ≤ (κ * K0 * M) ^ p := hpow
      _ = K * Real.exp ((p : ℝ) * f) := hpowEq
      _ ≤ K * Real.exp (L * S) := mul_le_mul_of_nonneg_left hexp_le hK0
      _ = K * Real.exp (L * (((A.test a).geometry.determination sign i).scale i z).re) := by
          simp only [S]

end Hilbert16.OwningSymbols
