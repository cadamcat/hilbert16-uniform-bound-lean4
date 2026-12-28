import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.CollarDefects
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.CutoffFringe
import Hilbert16.PackageProofs.TerminalIsolation.Thresholds
import Hilbert16.Separation.JoinEnvelope
/-!
# The entering exceptional term on old collars

The common rate and start controls absorb every entering exceptional
term into an arbitrarily small fraction of the preceding join cost.
Source: 03-separation.tex:270–294,1065–1116,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem leaf_log_mul_pow_le {c f : ℝ} {N : ℕ} (hc : 0 < c) (hf : 1 ≤ f) :
    Real.log (c ^ 2 * f * (1 + Real.log f) ^ N) ≤
      2 * Real.log c + ((N : ℝ) + 1) * f := by
  have hf0 : 0 < f := lt_of_lt_of_le zero_lt_one hf
  have h1 : 0 < 1 + Real.log f := by linarith [Real.log_nonneg hf]
  have hlogf : Real.log f ≤ f := by
    have h := Real.log_le_sub_one_of_pos hf0
    linarith
  have hlogle : Real.log (1 + Real.log f) ≤ f := by
    have h := Real.log_le_sub_one_of_pos h1
    linarith
  rw [Real.log_mul (mul_ne_zero (pow_ne_zero 2 hc.ne') hf0.ne') (pow_ne_zero N h1.ne'),
    Real.log_mul (pow_ne_zero 2 hc.ne') hf0.ne', Real.log_pow, Real.log_pow]
  push_cast
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

set_option maxHeartbeats 1000000 in
theorem leaf_entering_exceptional_on_collar
    {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {η : ℝ} (hη : 0 < η) :
    ∃ H : RateThreshold m, familyGate A H ∧
      ∀ p (hp : p.val + 1 < m) i u, H.Ready (A.test i).path u →
        ∀ sign (z : ℂ), z ∈ ((A.test i).geometry.room sign p).collar → z.re = u →
          (A.test i).path.enteringExceptional ⟨p.val + 1, hp⟩ ≤
            η * (A.test i).path.joinCost p u := by
  let c : ℝ := max 1 A.commonBound
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  let N : ℕ := A.polylogBound
  let C0 : ℝ := 2 * Real.log c + |A.startFloor| + c
  have hC0pos : 0 < C0 := by
    have hlog : 0 ≤ 2 * Real.log c := mul_nonneg (by norm_num) (Real.log_nonneg hc1)
    have hfloor : 0 ≤ |A.startFloor| := abs_nonneg _
    linarith
  obtain ⟨Tlin, hTlin⟩ := eventually_atTop.1
    ((isLittleO_pow_exp_pos_mul_atTop 1 (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (div_pos (half_pos hη) (by positivity : (0 : ℝ) < (N : ℝ) + 1)))
  obtain ⟨Tconst, hTconst⟩ := eventually_atTop.1
    ((isLittleO_pow_exp_pos_mul_atTop 0 (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (div_pos (half_pos hη) hC0pos))
  obtain ⟨T₁, hT₁, hExpHalf⟩ :=
    Hilbert16.Separation.exists_exp_half_le_scaled_exp_div_of_polylog A.commonBound (1 : ℝ)
      A.polylogBound A.commonBound_positive one_pos
  let T₀ : ℝ := max (max Tlin Tconst) (max T₁ 1)
  let logLevels : List (RateExpression m × ℝ) :=
    (Finset.univ.toList.map fun p : Fin m => (.logarithm p, T₀))
  let H : RateThreshold m := ⟨logLevels⟩
  have hgate : familyGate A H := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (show e ∈ logLevels from he)
    obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons p
    exact ⟨t, ht, hte.symm⟩
  refine ⟨H, hgate, ?_⟩
  intro p hp i u hH sign z hz hre
  let T := A.test i
  let G := T.geometry
  let P := T.path
  let next : Fin m := ⟨p.val + 1, hp⟩
  let Dent : ℝ := P.enteringExceptional next
  let f : ℝ := P.referenceLog p u
  let J : ℝ := P.joinCost p u
  have hfge : T₀ ≤ f := by
    have hmem : (.logarithm p, T₀) ∈ H.comparisons := by
      change (.logarithm p, T₀) ∈ logLevels
      exact List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
    have h := hH (.logarithm p, T₀) hmem
    simpa [RateExpression.eval, f] using h
  have hflin : Tlin ≤ f := ((le_max_left Tlin Tconst).trans (le_max_left _ _)).trans hfge
  have hfconst : Tconst ≤ f := ((le_max_right Tlin Tconst).trans (le_max_left _ _)).trans hfge
  have hfhalf : T₁ ≤ f := ((le_max_left T₁ 1).trans (le_max_right _ _)).trans hfge
  have hfOne : 1 ≤ f := ((le_max_right T₁ 1).trans (le_max_right _ _)).trans hfge
  have hfpos : 0 < f := zero_lt_one.trans_le hfOne
  have hstartp : (G.room sign p).start < u := by
    rw [← hre]
    exact hz.1.1
  have hratepos : 0 < P.rate p u := G.rates_positive sign p u hstartp
  have hrateupper : P.rate p u ≤
      A.commonBound * f * (1 + Real.log f) ^ A.polylogBound := by
    have hGconst : G.constant ≤ c := (A.geometry_bound i).trans (le_max_right _ _)
    have hGpoly : G.polylogPower ≤ N := A.polylog_bound i
    have hbase : 1 ≤ 1 + Real.log f := by linarith [Real.log_nonneg hfOne]
    have hpow : (1 + Real.log f) ^ G.polylogPower ≤
        (1 + Real.log f) ^ N := pow_le_pow_right₀ hbase hGpoly
    calc
      P.rate p u ≤ G.constant * f * (1 + Real.log f) ^ G.polylogPower :=
        (G.real_rate_bounds sign p p u hstartp).2
      _ ≤ A.commonBound * f * (1 + Real.log f) ^ G.polylogPower := by
        have hcf : G.constant * f ≤ A.commonBound * f :=
          mul_le_mul_of_nonneg_right (A.geometry_bound i) hfpos.le
        exact mul_le_mul_of_nonneg_right hcf (pow_nonneg (by linarith) _)
      _ ≤ A.commonBound * f * (1 + Real.log f) ^ N := by
        exact mul_le_mul_of_nonneg_left hpow
          (mul_nonneg A.commonBound_positive.le hfpos.le)
  have hrateupperC : P.rate p u ≤
      c * f * (1 + Real.log f) ^ N := by
    have hGconst : G.constant ≤ c := (A.geometry_bound i).trans (le_max_right 1 _)
    have hGpoly : G.polylogPower ≤ N := A.polylog_bound i
    have hbaseC : 1 ≤ 1 + Real.log f := by linarith [Real.log_nonneg hfOne]
    have hpowC : (1 + Real.log f) ^ G.polylogPower ≤
        (1 + Real.log f) ^ N := pow_le_pow_right₀ hbaseC hGpoly
    calc
      P.rate p u ≤ G.constant * f * (1 + Real.log f) ^ G.polylogPower :=
        (G.real_rate_bounds sign p p u hstartp).2
      _ ≤ c * f * (1 + Real.log f) ^ G.polylogPower := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hGconst hfpos.le)
          (pow_nonneg (by linarith [Real.log_nonneg hfOne]) _)
      _ ≤ c * f * (1 + Real.log f) ^ N :=
        mul_le_mul_of_nonneg_left hpowC (mul_nonneg hc0.le hfpos.le)
  have hExp : Real.exp (f / 2) ≤ J := by
    have h := hExpHalf f (P.rate p u) hfhalf hratepos hrateupper
    calc
      Real.exp (f / 2) ≤ 1 * (Real.exp f / P.rate p u) := h
      _ = Real.exp f / P.rate p u := by rw [one_mul]
      _ = P.scale p u / P.rate p u := by simp [FreePath.scale, f]
      _ = J := by simp [J, FreePath.joinCost]
  have hin := collar_inward_next G hp hz
  have hstartNext : (G.room sign next).start < u := by
    rw [← hre]
    exact hin.1.1
  have hnextpos : 0 < next.val := Nat.succ_pos _
  have hDentAff : Dent ≤ C0 + ((N : ℝ) + 1) * f := by
    by_cases hD : Dent ≤ G.constant
    · have hDc : Dent ≤ c := hD.trans ((A.geometry_bound i).trans (le_max_right 1 _))
      have hcC0 : c ≤ C0 := by
        have hlog : 0 ≤ 2 * Real.log c := mul_nonneg (by norm_num) (Real.log_nonneg hc1)
        have hfloor : 0 ≤ |A.startFloor| := abs_nonneg _
        linarith
      have hC0 : C0 ≤ C0 + ((N : ℝ) + 1) * f := by
        have hlinear : 0 ≤ ((N : ℝ) + 1) * f := by positivity
        linarith
      exact (hDc.trans hcC0).trans hC0
    · have hlarge : G.constant < Dent := lt_of_not_ge hD
      have hspeed := G.exceptional_large_speed sign next hnextpos u hstartNext hlarge
      have hfloor := A.start_floor i sign next hnextpos
      have hpred : (⟨next.val - 1, by omega⟩ : Fin m) = p := Fin.ext (by simp [next])
      rw [hpred] at hspeed
      have hspeedMul : Real.exp Dent * Real.exp (u - P.anchor) ≤ G.constant * P.rate p u := by
        have h := (div_le_iff₀ G.constant_positive).mp hspeed
        calc
          Real.exp Dent * Real.exp (u - P.anchor) ≤ P.rate p u * G.constant := h
          _ = G.constant * P.rate p u := mul_comm _ _
      have hexpFloor : Real.exp (-A.startFloor) ≤ Real.exp (u - P.anchor) :=
        Real.exp_le_exp.mpr (by linarith)
      have hstep1 : Real.exp Dent * Real.exp (-A.startFloor) ≤ G.constant * P.rate p u :=
        (mul_le_mul_of_nonneg_left hexpFloor (Real.exp_pos _).le).trans hspeedMul
      have hstep2 : Real.exp Dent ≤ G.constant * Real.exp A.startFloor * P.rate p u := by
        have heq : Real.exp Dent * Real.exp (-A.startFloor) * Real.exp A.startFloor =
            Real.exp Dent := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        calc
          Real.exp Dent = Real.exp Dent * Real.exp (-A.startFloor) * Real.exp A.startFloor := heq.symm
          _ ≤ (G.constant * P.rate p u) * Real.exp A.startFloor :=
            mul_le_mul_of_nonneg_right hstep1 (Real.exp_pos _).le
          _ = G.constant * Real.exp A.startFloor * P.rate p u := by ring
      have hGc : G.constant ≤ c := (A.geometry_bound i).trans (le_max_right 1 _)
      have hstep3 : Real.exp Dent ≤
          c * Real.exp A.startFloor * (c * f * (1 + Real.log f) ^ N) := by
        calc
          Real.exp Dent ≤ G.constant * Real.exp A.startFloor * P.rate p u := hstep2
          _ ≤ c * Real.exp A.startFloor * P.rate p u :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hGc (Real.exp_pos _).le) hratepos.le
          _ ≤ c * Real.exp A.startFloor * (c * f * (1 + Real.log f) ^ N) :=
            mul_le_mul_of_nonneg_left hrateupperC
              (mul_nonneg hc0.le (Real.exp_pos _).le)
      have hprod : c * Real.exp A.startFloor * (c * f * (1 + Real.log f) ^ N) =
          Real.exp A.startFloor * (c ^ 2 * f * (1 + Real.log f) ^ N) := by ring
      rw [hprod] at hstep3
      have hlogDent : Dent ≤
          Real.log (Real.exp A.startFloor * (c ^ 2 * f * (1 + Real.log f) ^ N)) := by
        rw [← Real.log_exp Dent]
        exact Real.log_le_log (Real.exp_pos _) hstep3
      have hinnerpos : 0 < c ^ 2 * f * (1 + Real.log f) ^ N := by
        exact mul_pos (mul_pos (pow_pos hc0 2) hfpos)
          (pow_pos (by linarith [Real.log_nonneg hfOne]) _)
      have hsplit :
          Real.log (Real.exp A.startFloor * (c ^ 2 * f * (1 + Real.log f) ^ N)) =
            A.startFloor + Real.log (c ^ 2 * f * (1 + Real.log f) ^ N) := by
        rw [Real.log_mul (Real.exp_pos _).ne' hinnerpos.ne', Real.log_exp]
      rw [hsplit] at hlogDent
      have hpoly := leaf_log_mul_pow_le hc0 hfOne (N := N)
      have hfloorAbs : A.startFloor ≤ |A.startFloor| := le_abs_self _
      calc
        Dent ≤ A.startFloor + Real.log (c ^ 2 * f * (1 + Real.log f) ^ N) := hlogDent
        _ ≤ |A.startFloor| + (2 * Real.log c + ((N : ℝ) + 1) * f) :=
          add_le_add hfloorAbs hpoly
        _ ≤ C0 + ((N : ℝ) + 1) * f := by
          dsimp [C0]
          have hcNonneg : 0 ≤ c := hc0.le
          linarith
  have hconst : C0 ≤ (η / 2) * Real.exp (f / 2) := by
    have h := hTconst f hfconst
    rw [pow_zero, Real.norm_eq_abs, abs_one, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at h
    have heq : η / 2 / C0 * Real.exp (1 / 2 * f) =
        ((η / 2) * Real.exp (f / 2)) / C0 := by
      have hhalf : 1 / 2 * f = f / 2 := by ring
      rw [hhalf]
      field_simp
    rw [heq] at h
    have hle := (le_div_iff₀ hC0pos).mp h
    calc
      C0 = 1 * C0 := (one_mul C0).symm
      _ ≤ (η / 2) * Real.exp (f / 2) := hle
  have hlin : ((N : ℝ) + 1) * f ≤ (η / 2) * Real.exp (f / 2) := by
    have h := hTlin f hflin
    rw [pow_one, Real.norm_eq_abs, abs_of_pos hfpos, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at h
    have hNpos : 0 < (N : ℝ) + 1 := by positivity
    have heq : η / 2 / ((N : ℝ) + 1) * Real.exp (1 / 2 * f) =
        ((η / 2) * Real.exp (f / 2)) / ((N : ℝ) + 1) := by
      have hhalf : 1 / 2 * f = f / 2 := by ring
      rw [hhalf]
      field_simp
    rw [heq] at h
    have hle := (le_div_iff₀ hNpos).mp h
    calc
      ((N : ℝ) + 1) * f = f * ((N : ℝ) + 1) := mul_comm _ _
      _ ≤ (η / 2) * Real.exp (f / 2) := hle
  have hDentExp : Dent ≤ η * Real.exp (f / 2) := by
    calc
      Dent ≤ C0 + ((N : ℝ) + 1) * f := hDentAff
      _ ≤ (η / 2) * Real.exp (f / 2) + (η / 2) * Real.exp (f / 2) := add_le_add hconst hlin
      _ = η * Real.exp (f / 2) := by ring
  have hDentJoin : Dent ≤ η * J := by
    calc Dent ≤ η * Real.exp (f / 2) := hDentExp
      _ ≤ η * J := mul_le_mul_of_nonneg_left hExp hη.le
  simpa [Dent, J] using hDentJoin


end Hilbert16.PackageProofs.FirstLeafTargetFamilies
