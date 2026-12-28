import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.BandComparisons
import Hilbert16.Separation.JoinRatios
/-!
Source points compared with a ready target. A bounded drop of the outer
logarithm confines the source to a short backward window, where every
adjacent gap stays positive and the outer gap keeps a fixed fraction.
Source: §3, lines 574–616, 700–712.
-/

open Set Filter Hilbert16.Blueprint

namespace Hilbert16.Separation

section Path

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Positive adjacent gaps order all reference logarithms. -/
theorem antitone_referenceLog_of_adjacent (P : FreePath F) (u : ℝ)
    (h : ∀ (i : Fin m) (hi : i.val + 1 < m), P.referenceLog ⟨i.val + 1, hi⟩ u ≤ P.referenceLog i u) :
    Antitone (fun l => P.referenceLog l u) := by
  intro a b hab
  have key : ∀ n (hn : n < m), a.val ≤ n → P.referenceLog ⟨n, hn⟩ u ≤ P.referenceLog a u := by
    intro n hn han
    induction n with
    | zero =>
      have : a = ⟨0, hn⟩ := Fin.ext (by simp only; omega)
      rw [this]
    | succ n ih =>
      rcases Nat.lt_or_ge a.val (n + 1) with h' | h'
      · exact (h ⟨n, by omega⟩ hn).trans (ih (by omega) (by omega))
      · have : a = ⟨n + 1, hn⟩ := Fin.ext (by simp only; omega)
        rw [this]
  exact key b.val b.isLt hab

/-- A bounded drop of the outer logarithm confines a source point to a short
backward window with positive adjacent gaps; the outer adjacent gap keeps a
fixed exponential fraction. -/
theorem source_window (geometry : AngularGeometry P) {p : Fin m} (hp : 0 < p.val)
    {ua uz D : ℝ} (hD : 0 ≤ D) (hua : geometry.commonStart < ua)
    (hza : geometry.commonStart < uz)
    (hpos : ∀ (i : Fin m) (hi : i.val + 1 < m),
      0 < P.referenceLog i ua - P.referenceLog ⟨i.val + 1, hi⟩ ua)
    (hdrop : P.referenceLog p ua - P.referenceLog p uz ≤ D)
    (hfp : geometry.constant * D + 1 ≤ P.referenceLog p uz) :
    ua - 1 ≤ uz ∧
      (∀ (i : Fin m) (hi : i.val + 1 < m),
        0 < P.referenceLog i uz - P.referenceLog ⟨i.val + 1, hi⟩ uz) ∧
      (P.referenceLog ⟨p.val - 1, by omega⟩ ua - P.referenceLog p ua) *
          Real.exp (-(geometry.constant * D)) ≤
        P.referenceLog ⟨p.val - 1, by omega⟩ uz - P.referenceLog p uz := by
  have hC := geometry.constant_positive
  have hq1 : (⟨p.val - 1, by omega⟩ : Fin m).val + 1 < m := by
    have := p.isLt; change p.val - 1 + 1 < m; omega
  have hqp : (⟨(⟨p.val - 1, by omega⟩ : Fin m).val + 1, hq1⟩ : Fin m) = p := by
    apply Fin.ext; change p.val - 1 + 1 = p.val; omega
  have hgq := hpos ⟨p.val - 1, by omega⟩ hq1
  rw [hqp] at hgq
  rcases le_or_gt ua uz with hfwd | hbwd
  · -- forward: everything increases
    refine ⟨by linarith, ?_, ?_⟩
    · intro i hi
      rcases eq_or_lt_of_le hfwd with h | h
      · rw [← h]; exact hpos i hi
      · have := gap_strictMonoOn geometry (show i < ⟨i.val + 1, hi⟩ from by
          change i.val < i.val + 1; omega) hua (hua.trans h) h
        simp only at this
        linarith [hpos i hi]
    · have hle : P.referenceLog ⟨p.val - 1, by omega⟩ ua - P.referenceLog p ua ≤
          P.referenceLog ⟨p.val - 1, by omega⟩ uz - P.referenceLog p uz := by
        rcases eq_or_lt_of_le hfwd with h | h
        · rw [h]
        · have hlt : (⟨p.val - 1, by omega⟩ : Fin m) < p := by
            change p.val - 1 < p.val; omega
          exact (gap_strictMonoOn geometry hlt hua (hua.trans h) h).le
      have hexp : Real.exp (-(geometry.constant * D)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith
  · -- backward: a short window
    have hfpos : 0 < P.referenceLog p uz := by nlinarith
    have hstep := referenceLog_sub_ge geometry p hza hbwd.le
    have hwindow : ua - uz ≤ 1 := by
      have h1 : P.referenceLog p uz / geometry.constant * (ua - uz) ≤ D := by linarith
      have h2 : geometry.constant * D < P.referenceLog p uz := by linarith
      by_contra hc
      have hc' := not_le.mp hc
      have h3 : P.referenceLog p uz / geometry.constant * 1 <
          P.referenceLog p uz / geometry.constant * (ua - uz) :=
        mul_lt_mul_of_pos_left hc' (div_pos hfpos hC)
      have h4 : D < P.referenceLog p uz / geometry.constant := by
        rw [lt_div_iff₀ hC]; linarith
      linarith
    refine ⟨by linarith, ?_, ?_⟩
    · intro i hi
      exact (adjacent_gap_backward geometry i hi hza hbwd.le (hpos i hi)).1
    · have h := (adjacent_gap_backward geometry ⟨p.val - 1, by omega⟩ hq1 hza hbwd.le
        (by rw [hqp]; exact hgq)).2
      rw [hqp] at h
      have hexp : Real.exp (-(geometry.constant * D)) ≤
          Real.exp (-(geometry.constant * (P.referenceLog p ua - P.referenceLog p uz))) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact (mul_le_mul_of_nonneg_left hexp hgq.le).trans h

/-- Every point of the original coupled domain lies after the common start. -/
theorem commonStart_lt_of_coupledDomain_mem {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {sign : Bool} {p : Fin m} {z : ℂ}
    (hz : z ∈ coupledDomain geometry sign p) : geometry.commonStart < z.re := by
  obtain ⟨j, _, hband, _⟩ := hz
  simpa only [geometry.common_start] using hband.1

end Path

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- On a join collar the adjacent outer scales agree up to one unit once the
join cost dominates a fixed multiple of the outer logarithm; only packet
readiness at the point is used. -/
theorem exists_join_adjacent_scale_unit (G : CoupledFamily A E p ell) :
    ∃ D : ℝ, 0 < D ∧ ∀ i sign (t : Fin m) (htp : t < p) z,
      z ∈ ((A.test i).geometry.room sign t).collar →
      G.bounds.threshold.Ready (A.test i).path z.re →
      Antitone (fun l => (A.test i).path.referenceLog l z.re) →
      (A.test i).geometry.error.value z.re ≤ 1 →
      D * (A.test i).path.referenceLog p z.re + |Real.log G.bounds.constant| ≤
        G.bounds.joinPrecision * (A.test i).path.joinCost t z.re →
      ‖((A.test i).geometry.determination sign
          ⟨t.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt htp) p.isLt⟩).scale p z -
        ((A.test i).geometry.determination sign t).scale p z‖ ≤ 1 := by
  obtain ⟨D, hD, hmultiplier⟩ := exists_band_difference_multiplier F
  refine ⟨D, hD, ?_⟩
  intro i sign t htp z hz hready horder herr hjoin
  have hjnext : t.val + 1 < m := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt htp) p.isLt
  let next : Fin m := ⟨t.val + 1, hjnext⟩
  have hnext : 0 < next.val := by dsimp only [next]; omega
  have hprev : (⟨next.val - 1, by omega⟩ : Fin m) = t := by
    apply Fin.ext
    dsimp only [next]
    omega
  have hz' : z ∈ ((A.test i).geometry.room sign next).domain := by
    apply (A.test i).geometry.entering_overlap sign next hnext
    simpa only [hprev] using hz
  have hnextp : next ≤ p := Nat.succ_le_of_lt htp
  set K := G.bounds.constant * Real.exp (-G.bounds.joinPrecision * (A.test i).path.joinCost t z.re)
    with hK
  have hbackground (l : Fin m) (_hrl : p ≤ l) :
      ‖((A.test i).geometry.determination sign t).background z l -
        ((A.test i).geometry.determination sign next).background z l‖ ≤ K := by
    have h := G.bounds.background_join i sign t hjnext l z hz hready
    rw [(E i).background_identity sign t l z hz.1,
      (E i).background_identity sign next l z hz'] at h
    exact h
  obtain ⟨_, hscale⟩ := hmultiplier (A.test i).path (A.test i).geometry sign sign t next p p p z
    K hz.1 hz' htp.le hnextp (by omega) le_rfl horder herr
    (mul_nonneg G.bounds.constant_positive.le (Real.exp_pos _).le) hbackground
  have h := hscale le_rfl
  rw [norm_sub_rev] at h
  have hK0 := G.bounds.constant_positive
  calc _ ≤ Real.exp (D * (A.test i).path.referenceLog p z.re) * K := h
    _ = G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
          G.bounds.joinPrecision * (A.test i).path.joinCost t z.re) := by
        rw [hK, sub_eq_add_neg, Real.exp_add, neg_mul]; ring
    _ ≤ G.bounds.constant * Real.exp (-Real.log G.bounds.constant) := by
        apply mul_le_mul_of_nonneg_left _ hK0.le
        apply Real.exp_le_exp.mpr
        linarith [neg_abs_le (Real.log G.bounds.constant), le_abs_self (Real.log G.bounds.constant)]
    _ = 1 := by rw [Real.exp_neg, Real.exp_log hK0]; field_simp

end Hilbert16.Separation

#print axioms Hilbert16.Separation.source_window
#print axioms Hilbert16.Separation.exists_join_adjacent_scale_unit
