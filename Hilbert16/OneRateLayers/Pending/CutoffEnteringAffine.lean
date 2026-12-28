import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.EnteringExceptionalLog
import Hilbert16.OneRateLayers.Pending.EnteringGuardBand
/-! # Affine entering-exceptional costs from current-scale bounds -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint

open scoped BigOperators

/-- For `t ≥ 0`, the power `(1 + t) ^ N` is at most `(2 N + 2) ^ N` times `exp (t / 2)`. -/
private theorem one_add_pow_le_exp_half_mul (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (1 + t) ^ N ≤ (2 * (N : ℝ) + 2) ^ N * Real.exp (t / 2) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hM : (0 : ℝ) < 2 * (N : ℝ) + 2 := by linarith
  have hdiv : (2 * (N : ℝ) + 2) * (t / (2 * (N : ℝ) + 2)) = t := by
    field_simp
  have h1 : 1 + t ≤ (2 * (N : ℝ) + 2) * (1 + t / (2 * (N : ℝ) + 2)) := by
    rw [mul_add, mul_one, hdiv]
    linarith
  have h2 : 1 + t / (2 * (N : ℝ) + 2) ≤ Real.exp (t / (2 * (N : ℝ) + 2)) := by
    linarith [Real.add_one_le_exp (t / (2 * (N : ℝ) + 2))]
  have h3 : (1 + t / (2 * (N : ℝ) + 2)) ^ N ≤ Real.exp (t / (2 * (N : ℝ) + 2)) ^ N :=
    pow_le_pow_left₀ (by positivity) h2 N
  have h4 : Real.exp (t / (2 * (N : ℝ) + 2)) ^ N = Real.exp (N * (t / (2 * (N : ℝ) + 2))) :=
    (Real.exp_nat_mul _ N).symm
  have h5 : (N : ℝ) * (t / (2 * (N : ℝ) + 2)) ≤ t / 2 := by
    have hNM : (N : ℝ) / (2 * (N : ℝ) + 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ hM]
      linarith
    have e1 : (N : ℝ) * (t / (2 * (N : ℝ) + 2)) = (N / (2 * (N : ℝ) + 2)) * t := by ring
    have e2 : t / 2 = (1 / 2) * t := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hNM ht
  calc (1 + t) ^ N ≤ ((2 * (N : ℝ) + 2) * (1 + t / (2 * (N : ℝ) + 2))) ^ N :=
        pow_le_pow_left₀ (by linarith) h1 N
    _ = (2 * (N : ℝ) + 2) ^ N * (1 + t / (2 * (N : ℝ) + 2)) ^ N := mul_pow _ _ _
    _ ≤ (2 * (N : ℝ) + 2) ^ N * Real.exp (t / (2 * (N : ℝ) + 2)) ^ N :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (2 * (N : ℝ) + 2) ^ N * Real.exp (N * (t / (2 * (N : ℝ) + 2))) := by rw [h4]
    _ ≤ (2 * (N : ℝ) + 2) ^ N * Real.exp (t / 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h5) (by positivity)

/-- A scale `exp f` that a polynomial buffer `(1 + f) ^ B` keeps below `X` is at most
`K₀ ^ 2 (1 + X) ^ 2`, where `K₀` bounds `(1 + t) ^ N` by `K₀ exp (t / 2)`. -/
private theorem exp_le_sq_mul_of_buffer (N B : ℕ) (K₀ : ℝ) (hK₀ : 0 ≤ K₀)
    (hpoly : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ N ≤ K₀ * Real.exp (t / 2))
    (f X : ℝ) (hf : 0 ≤ f) (hB : B ≤ N) (hX : 0 ≤ X)
    (hbuf : Real.exp f / (1 + f) ^ B ≤ X) :
    Real.exp f ≤ K₀ ^ 2 * (1 + X) ^ 2 := by
  have hpowpos : 0 < (1 + f) ^ B := pow_pos (by linarith) B
  have hg : Real.exp f ≤ X * (1 + f) ^ B := (div_le_iff₀ hpowpos).1 hbuf
  have hBN : (1 + f) ^ B ≤ (1 + f) ^ N := pow_le_pow_right₀ (by linarith) hB
  have hE : 0 < Real.exp (f / 2) := Real.exp_pos _
  have hsplit : Real.exp f = Real.exp (f / 2) * Real.exp (f / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 : Real.exp f ≤ X * (K₀ * Real.exp (f / 2)) :=
    calc Real.exp f ≤ X * (1 + f) ^ B := hg
      _ ≤ X * (1 + f) ^ N := mul_le_mul_of_nonneg_left hBN hX
      _ ≤ X * (K₀ * Real.exp (f / 2)) := mul_le_mul_of_nonneg_left (hpoly f hf) hX
  have h2 : Real.exp (f / 2) ≤ K₀ * X := by
    have h1' : Real.exp (f / 2) * Real.exp (f / 2) ≤ (K₀ * X) * Real.exp (f / 2) :=
      calc Real.exp (f / 2) * Real.exp (f / 2) = Real.exp f := hsplit.symm
        _ ≤ X * (K₀ * Real.exp (f / 2)) := h1
        _ = (K₀ * X) * Real.exp (f / 2) := by ring
    exact le_of_mul_le_mul_right h1' hE
  have h3 : Real.exp f ≤ (K₀ * X) * (K₀ * X) := by
    rw [hsplit]
    exact mul_le_mul h2 h2 hE.le (mul_nonneg hK₀ hX)
  have hX1 : X ≤ 1 + X := by linarith
  calc Real.exp f ≤ (K₀ * X) * (K₀ * X) := h3
    _ = K₀ ^ 2 * X ^ 2 := by ring
    _ ≤ K₀ ^ 2 * (1 + X) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX hX1 2) (sq_nonneg K₀)

/-- Along a free path, a later node has a reference logarithm bounded by a fixed power of an earlier
one, as the rates are ordered and comparable to the logarithm powers. -/
private theorem rate_chain_bound {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) {u : ℝ} (hstart : (G.room sign j).start < u)
    {r a : Fin m} (hra : r < a) (Mx : ℝ) (hMx : G.constant ≤ Mx) (Mp : ℕ)
    (hMp : G.polylogPower ≤ Mp) (hr1 : 1 < P.referenceLog r u) :
    P.referenceLog a u ≤ Mx ^ 2 * P.referenceLog r u ^ (Mp + 1) := by
  have hc := G.constant_positive
  have hlow := (G.real_rate_bounds sign j a u hstart).1
  have hup := (G.real_rate_bounds sign j r u hstart).2
  have hord := G.real_rate_order sign j r a u hstart hra
  have h1 : P.referenceLog a u / G.constant <
      G.constant * P.referenceLog r u * (1 + Real.log (P.referenceLog r u)) ^ G.polylogPower :=
    lt_of_le_of_lt hlow (lt_of_lt_of_le hord hup)
  have h2 := (div_lt_iff₀ hc).mp h1
  have hfr0 : 0 ≤ P.referenceLog r u := by linarith
  have hL : 0 ≤ Real.log (P.referenceLog r u) := Real.log_nonneg hr1.le
  have hg0 : 0 ≤ 1 + Real.log (P.referenceLog r u) := by linarith
  have hgf : 1 + Real.log (P.referenceLog r u) ≤ P.referenceLog r u := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < P.referenceLog r u)
    linarith
  have hgp : (1 + Real.log (P.referenceLog r u)) ^ G.polylogPower ≤
      P.referenceLog r u ^ G.polylogPower := pow_le_pow_left₀ hg0 hgf _
  have hfp : P.referenceLog r u ^ G.polylogPower ≤ P.referenceLog r u ^ Mp :=
    pow_le_pow_right₀ hr1.le hMp
  have hcc : G.constant * G.constant ≤ Mx ^ 2 := by
    rw [sq]; exact mul_le_mul hMx hMx hc.le (le_trans hc.le hMx)
  calc P.referenceLog a u ≤ G.constant * P.referenceLog r u *
        (1 + Real.log (P.referenceLog r u)) ^ G.polylogPower * G.constant := h2.le
    _ = (G.constant * G.constant) *
        (P.referenceLog r u * (1 + Real.log (P.referenceLog r u)) ^ G.polylogPower) := by ring
    _ ≤ Mx ^ 2 * (P.referenceLog r u * P.referenceLog r u ^ Mp) :=
        mul_le_mul hcc (mul_le_mul_of_nonneg_left (le_trans hgp hfp) hfr0) (by positivity)
          (sq_nonneg _)
    _ = Mx ^ 2 * P.referenceLog r u ^ (Mp + 1) := by ring

/-- A scalar bound on the current complex scales controls every later real reference scale. -/
private theorem current_scale_sq
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι)
    (i : ι) (sign : Bool) (j₀ : Fin m) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room sign j₀).domain)
    (X : ℝ) (hX : 0 ≤ X)
    (hhyp : ∀ l : Fin m, j₀ ≤ l →
      |(((T.test i).geometry.determination sign j₀).scale l z).re| +
        logPlusNorm (((T.test i).geometry.determination sign j₀).scale l z) ≤ X)
    (l : Fin m) (hl : j₀ ≤ l) :
    (T.test i).path.scale l z.re ≤
      ((2 * (T.bufferBound : ℝ) + 2) ^ T.bufferBound) ^ 2 * (1 + X) ^ 2 := by
  have hstart : ((T.test i).geometry.room sign j₀).start < z.re := hz.1
  have hf : 1 < (T.test i).path.referenceLog l z.re :=
    (T.test i).geometry.reference_positive sign j₀ l z.re hstart
  have hbuf := (T.test i).geometry.retained_buffer sign j₀ l z hl hz
  have hlog : 0 ≤
      logPlusNorm (((T.test i).geometry.determination sign j₀).scale l z) := by
    unfold logPlusNorm
    exact Real.log_nonneg (le_max_left _ _)
  have hZX : |(((T.test i).geometry.determination sign j₀).scale l z).re| ≤ X := by
    linarith [hhyp l hl, hlog]
  exact exp_le_sq_mul_of_buffer T.bufferBound (T.test i).geometry.bufferPower
    ((2 * (T.bufferBound : ℝ) + 2) ^ T.bufferBound) (by positivity)
    (fun t ht => one_add_pow_le_exp_half_mul T.bufferBound t ht)
    ((T.test i).path.referenceLog l z.re) X
    (by linarith) (T.buffer_bound i) hX
    (le_trans hbuf (le_trans (le_abs_self _) hZX))

/- Apply cutoff_referenceScale_le_of_scale with SAME U. Port the scalar part
of EnteringCostsOfCutoff: its rate_chain_bound and main proof through hC₂.
Replace every loss expression by arbitrary X; constants precede X. Use
enteringGuard_band and controlled_enteringExceptional_le_log for the guard.
At j=s.band use the cutoff's dependent node and coefficient support; at
j>s.band apply the reference-scale bound to the preceding node. -/
/-- A fixed scalar bound on the current scales gives an affine bound on each
entering-exceptional constant whose entering region contains the cutoff point.
The affine coefficient precedes the source, point and scalar bound.
Source: `02-flags.tex:602–630,793–805`; `03-separation.tex:149–172,174–204`;
`04-calculus.tex:407–429,455–489`. -/
theorem cutoff_enteringExceptional_le_affine_of_scale
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {core : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) {Ev : ∀ i, PacketEvaluation core (T.test i)}
    (U : UniformPacketBounds T Ev) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (s : PacketSourceIndex U),
      s.term.mechanism.joinIndex = none → ∀ (z : ℂ), z ∈ s.active →
      (T.test s.member).workingAnchor - R.backstep ≤ z.re →
      ∀ X : ℝ, 0 ≤ X →
      (∀ l : Fin m, s.band ≤ l →
        |(((T.test s.member).geometry.determination s.sign s.band).scale l z).re| +
          logPlusNorm (((T.test s.member).geometry.determination s.sign s.band).scale l z) ≤ X) →
      ∀ (sign : Bool) (j : Fin m),
        z ∈ ((T.test s.member).geometry.room sign j).belowSide →
        z ∉ ((T.test s.member).geometry.room sign j).fringe →
        (T.test s.member).path.enteringExceptional j ≤ C₂ + C₂ * X := by
  obtain ⟨C, hC0, hCb⟩ := controlled_enteringExceptional_le_log T
  have hband : ∀ s : PacketSourceIndex U, s.term.mechanism.joinIndex = none → 0 < s.band.val := by
    intro s hs
    cases hμ : s.term.mechanism with
    | join _ _ =>
      rw [hμ] at hs
      simp [SourceMechanism.joinIndex] at hs
    | cutoff _ r hr _ _ _ _ =>
      exact lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp hr)
  set Kb : ℝ := (2 * (T.bufferBound : ℝ) + 2) ^ T.bufferBound with hKb
  obtain ⟨S, _, hSr⟩ : ∃ S : ℝ, 0 ≤ S ∧ ∀ r : Fin m, ∑ l : Fin m, |F.coefficient r l| ≤ S :=
    ⟨∑ r : Fin m, ∑ l : Fin m, |F.coefficient r l|,
      Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun l _ => abs_nonneg _)),
      fun r => Finset.single_le_sum (f := fun r : Fin m => ∑ l : Fin m, |F.coefficient r l|)
        (fun r _ => Finset.sum_nonneg (fun l _ => abs_nonneg _)) (Finset.mem_univ r)⟩
  obtain ⟨Tt, hTt1, hTt⟩ : ∃ Tt : ℝ, 1 ≤ Tt ∧ S * Kb ^ 2 + T.commonBound ≤ Tt :=
    ⟨max 1 (S * Kb ^ 2 + T.commonBound), le_max_left _ _, le_max_right _ _⟩
  have hMx : 0 < T.commonBound := T.commonBound_positive
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 * (T.polylogBound + 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = (T.commonBound ^ 2 + 1) * Tt ^ (T.polylogBound + 1) + Kb ^ 2 :=
    ⟨_, rfl⟩
  have hTp1 : 1 ≤ Tt ^ (T.polylogBound + 1) := one_le_pow₀ hTt1
  have hTp0 : 0 ≤ Tt ^ (T.polylogBound + 1) := by linarith
  have hKQ : Kb ^ 2 ≤ Q := by rw [hQdef]; nlinarith [sq_nonneg T.commonBound]
  have hTQ : Tt ^ (T.polylogBound + 1) ≤ Q := by
    rw [hQdef]; nlinarith [sq_nonneg T.commonBound, sq_nonneg Kb]
  have hMQ : T.commonBound ^ 2 * Tt ^ (T.polylogBound + 1) ≤ Q := by
    rw [hQdef]; nlinarith [sq_nonneg Kb]
  have hQ1 : 1 ≤ Q := le_trans hTp1 hTQ
  have hQ0 : 0 ≤ Q := by linarith
  have hC₂0 : 0 ≤ |C + C * Real.log Q| + C * (N : ℝ) :=
    add_nonneg (abs_nonneg _) (mul_nonneg hC0 (Nat.cast_nonneg _))
  refine ⟨|C + C * Real.log Q| + C * (N : ℝ), hC₂0, ?_⟩
  intro s hs z hz hcut X hX0 hhyp sign j hb hf
  have hzD : z ∈ ((T.test s.member).geometry.room s.sign s.band).domain :=
    PacketSourceIndex.mem_room_of_mem_active hz
  have hcs : (T.test s.member).geometry.commonStart < z.re := by
    have h := hzD.1
    rwa [(T.test s.member).geometry.common_start] at h
  rcases enteringGuard_band (T.test s.member).geometry (hband s hs) hzD hb hf with hj0 | hjle
  · have hE0 : (T.test s.member).path.enteringExceptional j = 0 := by
      simp [FreePath.enteringExceptional, hj0]
    rw [hE0]
    exact add_nonneg hC₂0 (mul_nonneg hC₂0 hX0)
  · have hjpos : 0 < j.val := lt_of_lt_of_le (hband s hs) (Fin.le_def.mp hjle)
    have hEb := hCb s.member j hjpos z.re hcs
    have hsc : ∀ l : Fin m, s.band ≤ l →
        Real.exp ((T.test s.member).path.referenceLog l z.re) ≤ Kb ^ 2 * (1 + X) ^ 2 := by
      intro l hl
      have hscale := current_scale_sq T s.member s.sign s.band z hzD X hX0 hhyp l hl
      simpa [FreePath.scale, ← hKb] using hscale
    have hX1 : 1 ≤ 1 + X := by linarith
    have hNle2 : (1 + X) ^ 2 ≤ (1 + X) ^ N := pow_le_pow_right₀ hX1 (by omega)
    have hQN : 0 ≤ (1 + X) ^ N := pow_nonneg (by linarith) _
    have hfb : (T.test s.member).path.referenceLog ⟨j.val - 1, by omega⟩ z.re ≤
        Q * (1 + X) ^ N := by
      have hstartR : ∀ (sg : Bool) (i : Fin m),
          ((T.test s.member).geometry.room sg i).start < z.re := by
        intro sg i
        rw [(T.test s.member).geometry.common_start]
        exact hcs
      rcases eq_or_lt_of_le hjle with hjeq | hjlt
      · subst hjeq
        cases hμ : s.term.mechanism with
        | join _ _ =>
          rw [hμ] at hs
          simp [SourceMechanism.joinIndex] at hs
        | cutoff _ r hr hd hl _ _ =>
          have hPstart : (T.test s.member).path.start < z.re :=
            lt_of_le_of_lt (T.test s.member).geometry.path_start hcs
          have hdep := (T.test s.member).path.dependent_agreement r z.re hPstart hd
          have hterm : ∀ l : Fin m,
              F.coefficient r l * Real.exp ((T.test s.member).path.referenceLog l z.re) ≤
                |F.coefficient r l| * (Kb ^ 2 * (1 + X) ^ 2) := by
            intro l
            by_cases hlb : s.band ≤ l
            · exact le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
                (mul_le_mul_of_nonneg_left (hsc l hlb) (abs_nonneg _))
            · have hlt : l < s.band := lt_of_not_ge hlb
              rw [hl l hlt]
              simp
          have hsum : ∑ l : Fin m, F.coefficient r l *
              Real.exp ((T.test s.member).path.referenceLog l z.re) ≤
                S * (Kb ^ 2 * (1 + X) ^ 2) := by
            calc ∑ l : Fin m, F.coefficient r l *
                  Real.exp ((T.test s.member).path.referenceLog l z.re)
                ≤ ∑ l : Fin m, |F.coefficient r l| * (Kb ^ 2 * (1 + X) ^ 2) :=
                  Finset.sum_le_sum (fun l _ => hterm l)
              _ = (∑ l : Fin m, |F.coefficient r l|) * (Kb ^ 2 * (1 + X) ^ 2) := by
                  rw [Finset.sum_mul]
              _ ≤ S * (Kb ^ 2 * (1 + X) ^ 2) :=
                  mul_le_mul_of_nonneg_right (hSr r) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          have hbg : (T.test s.member).path.referenceBackground z.re r ≤ T.commonBound := by
            have hdom := T.background_domain s.member s.sign s.band r ⟨hzD, hcut⟩
            have hmem : (z.re : ℂ) + Complex.I * (z.im : ℂ) ∈
                (T.backgroundControl s.member s.sign s.band r).domain := by
              have hz_eq : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
                apply Complex.ext <;> simp
              rw [hz_eq]
              exact hdom
            have hjb := (T.backgroundControl s.member s.sign s.band r).real_jet_bound 0
              (Nat.zero_le _) z.re ⟨z.im, hmem⟩
            have hcon := T.background_bound s.member s.sign s.band r
            simp only [realJet, Function.iterate_zero, id_eq] at hjb
            rw [T.background_reference, Complex.norm_real, Real.norm_eq_abs] at hjb
            exact le_trans (le_abs_self _) (le_trans hjb hcon)
          have hfr1 : 1 < (T.test s.member).path.referenceLog r z.re :=
            (T.test s.member).geometry.reference_positive s.sign s.band r z.re (hstartR _ _)
          have hfr : (T.test s.member).path.referenceLog r z.re ≤ Tt * (1 + X) ^ 2 := by
            rw [hdep]
            have h1 : 1 ≤ (1 + X) ^ 2 := one_le_pow₀ hX1
            have h2 : (S * Kb ^ 2 + T.commonBound) * (1 + X) ^ 2 ≤ Tt * (1 + X) ^ 2 :=
              mul_le_mul_of_nonneg_right hTt (sq_nonneg _)
            have h3 : T.commonBound ≤ T.commonBound * (1 + X) ^ 2 :=
              le_mul_of_one_le_right hMx.le h1
            have h4 : (S * Kb ^ 2 + T.commonBound) * (1 + X) ^ 2 =
                S * (Kb ^ 2 * (1 + X) ^ 2) + T.commonBound * (1 + X) ^ 2 := by ring
            linarith [hsum, hbg]
          have hTt_le : Tt ≤ Tt ^ (T.polylogBound + 1) := le_self_pow₀ hTt1 (by omega)
          have hTpN : Tt * (1 + X) ^ 2 ≤ Q * (1 + X) ^ N :=
            le_trans (mul_le_mul hTt_le hNle2 (sq_nonneg _) hTp0)
              (mul_le_mul_of_nonneg_right hTQ hQN)
          by_cases hra : r.val = s.band.val - 1
          · have hidx : (⟨s.band.val - 1, by omega⟩ : Fin m) = r :=
              Fin.ext (by show s.band.val - 1 = r.val; omega)
            rw [hidx]
            exact le_trans hfr hTpN
          · have hlt : r < (⟨s.band.val - 1, by omega⟩ : Fin m) := by
              rw [Fin.lt_def]
              show r.val < s.band.val - 1
              omega
            have hrate := rate_chain_bound (T.test s.member).geometry s.sign s.band
              (hstartR s.sign s.band) hlt T.commonBound (T.geometry_bound s.member)
              T.polylogBound (T.polylog_bound s.member) hfr1
            have hfr0 : 0 ≤ (T.test s.member).path.referenceLog r z.re := by linarith
            have hpow : (T.test s.member).path.referenceLog r z.re ^ (T.polylogBound + 1) ≤
                (Tt * (1 + X) ^ 2) ^ (T.polylogBound + 1) := pow_le_pow_left₀ hfr0 hfr _
            have hpow2 : (Tt * (1 + X) ^ 2) ^ (T.polylogBound + 1) =
                Tt ^ (T.polylogBound + 1) * (1 + X) ^ N := by
              rw [mul_pow, ← pow_mul, hN]
            calc (T.test s.member).path.referenceLog ⟨s.band.val - 1, by omega⟩ z.re
                ≤ T.commonBound ^ 2 *
                    (T.test s.member).path.referenceLog r z.re ^ (T.polylogBound + 1) := hrate
              _ ≤ T.commonBound ^ 2 * (Tt ^ (T.polylogBound + 1) * (1 + X) ^ N) :=
                  mul_le_mul_of_nonneg_left (le_trans hpow (le_of_eq hpow2)) (sq_nonneg _)
              _ = (T.commonBound ^ 2 * Tt ^ (T.polylogBound + 1)) * (1 + X) ^ N := by ring
              _ ≤ Q * (1 + X) ^ N := mul_le_mul_of_nonneg_right hMQ hQN
      · have hjl : s.band ≤ (⟨j.val - 1, by omega⟩ : Fin m) := by
          rw [Fin.le_def]
          have := Fin.lt_def.mp hjlt
          show s.band.val ≤ j.val - 1
          omega
        have hsc' := hsc _ hjl
        have hfle : (T.test s.member).path.referenceLog ⟨j.val - 1, by omega⟩ z.re ≤
            Real.exp ((T.test s.member).path.referenceLog ⟨j.val - 1, by omega⟩ z.re) := by
          linarith [Real.add_one_le_exp
            ((T.test s.member).path.referenceLog ⟨j.val - 1, by omega⟩ z.re)]
        exact le_trans hfle (le_trans hsc' (mul_le_mul hKQ hNle2 (sq_nonneg _) hQ0))
    have hf1 : 1 < (T.test s.member).path.referenceLog ⟨j.val - 1, by omega⟩ z.re :=
      (T.test s.member).geometry.reference_positive s.sign j _ z.re
        (by rw [(T.test s.member).geometry.common_start]; exact hcs)
    have hlogf : Real.log ((T.test s.member).path.referenceLog ⟨j.val - 1, by omega⟩ z.re) ≤
        Real.log Q + (N : ℝ) * X := by
      have hposf : 0 < (T.test s.member).path.referenceLog ⟨j.val - 1, by omega⟩ z.re := by
        linarith
      have h1 := Real.log_le_log hposf hfb
      have hQpos : (0 : ℝ) < Q := by linarith
      have hXpos : (0 : ℝ) < 1 + X := by linarith
      rw [Real.log_mul hQpos.ne' (pow_pos hXpos N).ne', Real.log_pow] at h1
      have h2 := Real.log_le_sub_one_of_pos hXpos
      nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N)]
    have hCl : C * Real.log ((T.test s.member).path.referenceLog ⟨j.val - 1, by omega⟩ z.re) ≤
        C * (Real.log Q + (N : ℝ) * X) := mul_le_mul_of_nonneg_left hlogf hC0
    have hfinal : C + C * Real.log Q + C * (N : ℝ) * X ≤
        |C + C * Real.log Q| + C * (N : ℝ) +
          (|C + C * Real.log Q| + C * (N : ℝ)) * X := by
      nlinarith [le_abs_self (C + C * Real.log Q),
        mul_nonneg (abs_nonneg (C + C * Real.log Q)) hX0,
        mul_nonneg (mul_nonneg hC0 (Nat.cast_nonneg N)) hX0]
    nlinarith [hEb, hCl, hfinal]

end Hilbert16.OneRateLayers
