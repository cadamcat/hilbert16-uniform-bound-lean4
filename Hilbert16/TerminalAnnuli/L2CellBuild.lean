import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.CompLetter
import Hilbert16.TerminalAnnuli.L2BigRoom
import Hilbert16.TerminalAnnuli.L2CellSpec
import Hilbert16.TerminalAnnuli.L2CenterSet
import Hilbert16.TerminalAnnuli.L2LibRoom
import Hilbert16.TerminalAnnuli.L2LongCover
import Hilbert16.TerminalAnnuli.L2Rates
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L2RoomClosed
import Hilbert16.TerminalAnnuli.L2ShortCase
import Hilbert16.TerminalAnnuli.L2SpecData
import Hilbert16.TerminalAnnuli.L2TrimLen
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogField
import Hilbert16.TerminalAnnuli.LogPathZero
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.RoomFit
import Hilbert16.TerminalAnnuli.ShortLetter
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# One cell of the bounded-slope logarithmic catalog

Around every admissible center the logarithmic spec, two large trim rooms,
one library room and a trim length are fixed. Every increasing subarc whose
parameter pair is close enough to the center is represented by one of the
finitely many short or trimmed letters of the cell, over all pairs of
charts. The finite expression systems of these letters are supplied as
explicit data.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Finite expression systems for the short and trimmed letters of an atlas,
for large rooms with state room to spare. -/
structure L2LiteralSystems (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε) where
  short : ∀ {nL nR : ℕ} (D : LogSpecData nL nR N.profiles.count N.factor.ordinaryCount)
    (M1 : MixedRoom D.spec) (Lmax : ℝ), 0 < Lmax → RoomFit M1 → ∀ (i j : Fin C.count),
    TerminalLetterSystem (shortPresentation C i j D M1 Lmax)
  comp : ∀ {nL nR : ℕ} (D : LogSpecData nL nR N.profiles.count N.factor.ordinaryCount)
    (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec) (Δ : ℝ) (M : MixedRoom D.spec),
    RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)) →
    0 < Δ → RoomFit M1 → RoomFit M2 → ∀ (i j : Fin C.count),
    TerminalLetterSystem (compPresentation C i j D M1 M2 Δ M)

/-- The uniform displacement cap. -/
def l2Z {ε : ℝ} (N : AnnulusForm P ε) (F : TerminalAnalyticFrame) (cs Cs : ℝ) : ℝ :=
  Cs * (4 * N.factor.field.bound / N.factor.radius) *
    (2 * N.profiles.count * ε) * (2 / (l2Margin F cs / 2))

/-- The profile radius of the cell specs. -/
def l2RhoX {ε : ℝ} (N : AnnulusForm P ε) (F : TerminalAnalyticFrame) : ℝ :=
  N.factor.radius / (4 * Real.exp (frameBetaMax F))

/-- The parameter radius of the cell specs. -/
def l2RhoEta {ε : ℝ} (N : AnnulusForm P ε) : ℝ := min (N.factor.radius / 2) 1

/-- The large trim amplitude. -/
def l2Big {ε : ℝ} (N : AnnulusForm P ε) (F : TerminalAnalyticFrame) (cs Cs : ℝ) : ℝ :=
  2 * ε * Real.exp (frameBetaMax F * l2Z N F cs Cs)

/-- Smallness of the tolerance in the bounded-slope regime. -/
structure L2Small {ε : ℝ} (N : AnnulusForm P ε) (F : TerminalAnalyticFrame) (cs Cs : ℝ) :
    Prop where
  eps_pos : 0 < ε
  eps_radius : ε < N.factor.radius / 2
  eps_slope : frameBetaMax F * Cs * ε ≤ (l2Margin F cs / 2) / 2
  big_profile : l2Big N F cs Cs ≤ l2RhoX N F / 4
  big_state : l2Big N F cs Cs ≤ ((1 - 1 / 2) / 4) /
    ((2 * ((Cs + 2) * (2 * N.factor.field.bound)) / l2RhoX N F) *
      ((N.profiles.count : ℝ) * (2 / l2Margin F cs)) + 1)

theorem logSpec_fast_cards {nL nR r k : ℕ} (D : LogSpecData nL nR r k)
    (hL : D.fastL = Finset.univ) (hR : D.fastR = Finset.univ) :
    ((D.spec.left.fast.card : ℕ) : ℝ) + ((D.spec.right.fast.card : ℕ) : ℝ) = (r : ℝ) := by
  have h := Fintype.card_congr D.σ
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  show ((D.fastL).card : ℝ) + ((D.fastR).card : ℝ) = r
  rw [hL, hR]
  simp only [Finset.card_univ, Fintype.card_fin]
  exact_mod_cast h

theorem l2Z_nonneg {ε : ℝ} (N : AnnulusForm P ε) (F : TerminalAnalyticFrame) {cs Cs : ℝ}
    (hcs : 0 < cs) (hCs : 0 ≤ Cs) (hε : 0 ≤ ε) : 0 ≤ l2Z N F cs Cs := by
  unfold l2Z
  have hB := N.factor.field.bound_positive
  have hρ := N.factor.radius_positive
  have hm := l2Margin_pos F hcs
  have : 0 ≤ 4 * N.factor.field.bound / N.factor.radius := by positivity
  positivity

/-- One cell of the bounded-slope catalog. -/
theorem l2_cell (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
    (hm1 : N.statePower = 1) (hc0 : N.clockPower = 0)
    (cs Cs : ℝ) (hcs : 0 < cs)
    (hsm : L2Small N F cs Cs) (Lit : L2LiteralSystems C N)
    (x0 : Space (a + 2)) (hx0 : x0 ∈ P.region)
    (q : Space (N.factor.ordinaryCount + 1)) (hq : q ∈ l2CenterSet C N (l2Margin F cs) cs Cs) :
    ∃ rad > 0, ∃ letters : List TerminalLetter, ∀ V, V.DegreeLE d → ∀ curve start finish,
      ScalarSubarc P V curve start finish →
      |N.amplitude (A.parameter V)| ≤ Cs →
      ‖l2Pair C N (A.parameter V) - q‖ < rad →
      (C.sign : ℝ) * logClockAlong P V curve start <
        (C.sign : ℝ) * logClockAlong P V curve finish →
      ∃ L ∈ letters, Nonempty (TerminalSubarc L V curve start finish) := by
  classical
  obtain ⟨hcu, hlo, hhi, hsep⟩ := hq
  have hε := hsm.eps_pos
  set m := l2Margin F cs with hmdef
  have hm : 0 < m := l2Margin_pos F hcs
  set βmax := frameBetaMax F with hβmaxdef
  have hβmax : 0 < βmax := frameBetaMax_pos F
  have hβ : ∀ j, |(((N.profiles.statePower j : ℚ)) : ℝ)| ≤ βmax :=
    fun j => l2_beta_bound N F hfit j
  set ρ := N.factor.radius with hρdef
  have hρ : 0 < ρ := N.factor.radius_positive
  have hCs : 0 ≤ Cs := le_trans (abs_nonneg _) hhi
  set A0c := q (Fin.last _) with hA0cdef
  have hA0 : A0c ≠ 0 := abs_pos.mp (lt_of_lt_of_le hcs hlo)
  set kap := l2CellSign A0c
  have hkap : (kap : ℝ) * |A0c| = A0c := l2CellSign_spec A0c hA0
  set ρη := l2RhoEta N with hρηdef
  have hρη : 0 < ρη := lt_min (by linarith) one_pos
  have hρηρ : ρη ≤ ρ := le_trans (min_le_left _ _) (by linarith)
  have hρη1 : ρη ≤ 1 := min_le_right _ _
  set ρX := l2RhoX N F with hρXdef
  have hρX : 0 < ρX := div_pos hρ (by positivity)
  have hρXe : ρX * Real.exp (βmax * 1) = ρ / 4 := by
    rw [hρXdef, l2RhoX, mul_one]
    field_simp
    rw [hρdef, hβmaxdef]
    ring
  have hAmax : (0 : ℝ) < Cs + 2 := by linarith
  have hcb := factor_center_bounds N x0 hx0
  have hsnoc : (Fin.snoc (α := fun _ => ℝ) (fun l => q (Fin.castSucc l)) A0c :
      Space (N.factor.ordinaryCount + 1)) = q := Fin.snoc_init_self q
  have room : ∀ (E : ComplexSpace (leftCount (l2LeftSet C N A0c)))
      (H : ComplexSpace (rightCount (l2LeftSet C N A0c))) (z : ℂ)
      (η : ComplexSpace (N.factor.ordinaryCount + 1)),
      ‖E‖ < ρX → ‖H‖ < ρX → ‖z‖ < 1 → ‖η - complexify q‖ < ρη →
        Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η ∈
          (logField (partitionEquiv (l2LeftSet C N A0c)) N.profiles.statePower
            N.factor.field (Cs + 2) hAmax).domain := by
    intro E H z η hE hH hz hη
    refine logField_room_closed _ _ N.factor.field (Cs + 2) hAmax N.factor.center ρ hρ
      N.factor.larger_room (fun l => q (Fin.castSucc l)) ε hcu hcb.1 hcb.2 βmax ρη ρX 1 hβ
      hβmax.le hρηρ (by rw [hρXe]; linarith [hsm.eps_radius]) A0c (by linarith) E H z η
      hE hH hz ?_
    rw [hsnoc]
    exact hη
  set D := l2SpecData C N kap A0c hkap hA0 m hm hsep (Cs + 2) hAmax 1 ρη ρX one_pos hρη hρX
    q room with hDdef
  have hDσ : D.σ = partitionEquiv (l2LeftSet C N A0c) := rfl
  have hDa : D.a = fun j => C.sign * N.profiles.clockPower j := rfl
  have hDβ : D.β = N.profiles.statePower := rfl
  have hDκ : D.κ = kap := rfl
  have hDlower : D.lower = m := rfl
  have hDF : D.factor = N.factor.field := rfl
  set Z := l2Z N F cs Cs with hZdef
  have hZ0 : 0 ≤ Z := l2Z_nonneg N F hcs hCs hε.le
  have hZ : Cs * (4 * N.factor.field.bound / N.factor.radius) *
      (2 * N.profiles.count * ε) * (2 / (m / 2)) ≤ Z := le_rfl
  set b := l2Big N F cs Cs with hbdef
  have hb : 0 < b := by
    rw [hbdef, l2Big]; positivity
  have hexp1 : 1 ≤ Real.exp (βmax * Z) := Real.one_le_exp (mul_nonneg hβmax.le hZ0)
  have hbE : ε ≤ b := by
    rw [hbdef, l2Big]; nlinarith
  have hbH : ε * Real.exp (βmax * Z) < b := by
    rw [hbdef, l2Big]
    have : 0 < ε * Real.exp (βmax * Z) := by positivity
    linarith
  have hslopeLim : |A0c| + 1 < Cs + 2 := by linarith
  -- big trim rooms
  have hb3 : ∀ {nL nR : ℕ} (D' : LogSpecData nL nR N.profiles.count N.factor.ordinaryCount),
      D'.stateRadius = 1 → D'.profileRadius = ρX → D'.lower = m → D'.Amax = Cs + 2 →
      D'.factor = N.factor.field → D'.fastL = Finset.univ → D'.fastR = Finset.univ →
      b ≤ ((D'.spec.stateRadius - 1 / 4) / 4) /
        ((2 * D'.spec.field.bound / D'.spec.profileRadius *
          ((D'.spec.left.fast.card + D'.spec.right.fast.card) * (2 / D'.spec.fastLower))) + 1) := by
    intro nL nR D' h1 h2 h3 h4 h5 h6 h7
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (show (D'.spec.stateRadius - 1 / 2) / 4 ≤ (D'.spec.stateRadius - 1 / 4) / 4 by linarith)
      (by have := D'.spec.field.bound_positive; have := D'.spec.profileRadius_positive
          have := D'.spec.fastLower_positive; positivity))
    have hc := logSpec_fast_cards D' h6 h7
    have e1 : D'.spec.stateRadius = 1 := h1
    have e2 : D'.spec.profileRadius = ρX := h2
    have e3 : D'.spec.fastLower = m := h3
    have e4 : D'.spec.field.bound = (Cs + 2) * (2 * N.factor.field.bound) := by
      show D'.Amax * (2 * D'.factor.bound) = _
      rw [h4, h5]
    rw [e1, e2, e3, e4]
    have := hsm.big_state
    convert this using 4
    push_cast at hc ⊢
    rw [hc]
  obtain ⟨M1, hM1amp, hM1i, hM1p, hM1s⟩ := bigtrim_room_exists D.spec b (1 / 4) (ρη / 2) (Cs + 2)
    hb (by show b ≤ ρX / 4; exact hsm.big_profile)
    (hb3 D rfl rfl rfl rfl rfl rfl rfl) (by norm_num) (by show (1 / 4 : ℝ) < 1; norm_num)
    (by linarith) (by show ρη / 2 < ρη; linarith) (by show |A0c| + 1 < Cs + 2; exact hslopeLim)
  obtain ⟨M2, hM2amp, hM2i, hM2p, hM2s⟩ := bigtrim_room_exists D.reverse.spec b (1 / 4) (ρη / 2)
    (Cs + 2) hb (by show b ≤ ρX / 4; exact hsm.big_profile)
    (hb3 D.reverse rfl rfl rfl rfl rfl rfl rfl) (by norm_num) (by show (1 / 4 : ℝ) < 1; norm_num)
    (by linarith) (by show ρη / 2 < ρη; linarith) (by show |A0c| + 1 < Cs + 2; exact hslopeLim)
  -- library room
  obtain ⟨M, _, hMp, hMs, hlib⟩ := library_room_exists D.spec rfl (1 / 2) (ρη / 2) (Cs + 2)
    (by norm_num) (by show (1 / 2 : ℝ) < 1; norm_num) (by linarith)
    (by show ρη / 2 < ρη; linarith) (by show |A0c| + 1 < Cs + 2; exact hslopeLim)
  have lib := Classical.choice hlib
  -- trim length
  obtain ⟨Δ, hΔ, hΔcap⟩ := trim_length_exists (m / 2) (ε * Real.exp (βmax * Z)) (M.amp / 2)
    (by linarith) (by positivity) (by linarith [M.amp_pos])
  have hm4 : (m / 2) / 2 = m / 4 := by ring
  rw [hm4] at hΔcap
  have hdecay : 0 < Real.exp (-(m / 4) * Δ) := Real.exp_pos _
  have hcapE : ε * Real.exp (-(m / 4) * Δ) < M.amp := by
    have h1 : ε * Real.exp (-(m / 4) * Δ) ≤ ε * Real.exp (βmax * Z) * Real.exp (-(m / 4) * Δ) := by
      have := mul_le_mul_of_nonneg_left hexp1 hε.le
      nlinarith
    linarith [M.amp_pos]
  have hcapH : ε * Real.exp (-(m / 4) * Δ) * Real.exp (βmax * Z) < M.amp := by
    have : ε * Real.exp (-(m / 4) * Δ) * Real.exp (βmax * Z) =
        ε * Real.exp (βmax * Z) * Real.exp (-(m / 4) * Δ) := by ring
    rw [this]
    linarith [M.amp_pos]
  set Lmax := 2 * Δ + 1
  have hLmax : 0 < Lmax := by simp only [Lmax]; linarith
  have hfit1 : RoomFit M1 := ⟨by rw [hM1i]; show (1 / 4 : ℝ) < 1 / 3; norm_num,
    by rw [hM1p]; show 2 * (ρη / 2) ≤ ρη; linarith⟩
  have hfit2 : RoomFit M2 := ⟨by rw [hM2i]; show (1 / 4 : ℝ) < 1 / 3; norm_num,
    by rw [hM2p]; show 2 * (ρη / 2) ≤ ρη; linarith⟩
  -- radius and letters
  set rad := min M.pSlack (min (ρη / 2) (min cs (m / (2 * βmax)))) with hraddef
  have hrad : 0 < rad := lt_min M.pSlack_pos (lt_min (by linarith) (lt_min hcs (by positivity)))
  let letters : List TerminalLetter :=
    (List.product (List.finRange C.count) (List.finRange C.count)).flatMap fun ij =>
      [shortLetter C ij.1 ij.2 D M1 Lmax (Lit.short D M1 Lmax hLmax hfit1 ij.1 ij.2) N.factor.ordinary
          (signedAmp C N) (annulusChi N),
        compLetter C ij.1 ij.2 D M1 M2 Δ M lib (Lit.comp D M1 M2 Δ M lib hΔ hfit1 hfit2 ij.1 ij.2)
          N.factor.ordinary (signedAmp C N) (annulusChi N)]
  have hmemS : ∀ i j, shortLetter C i j D M1 Lmax (Lit.short D M1 Lmax hLmax hfit1 i j) N.factor.ordinary
      (signedAmp C N) (annulusChi N) ∈ letters := by
    intro i j
    refine List.mem_flatMap.mpr ⟨(i, j), ?_, ?_⟩
    · exact List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩
    · simp
  have hmemC : ∀ i j, compLetter C i j D M1 M2 Δ M lib (Lit.comp D M1 M2 Δ M lib hΔ hfit1 hfit2 i j)
      N.factor.ordinary (signedAmp C N) (annulusChi N) ∈ letters := by
    intro i j
    refine List.mem_flatMap.mpr ⟨(i, j), ?_, ?_⟩
    · exact List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩
    · simp
  refine ⟨rad, hrad, letters, ?_⟩
  intro V hV curve start finish h hAup hclose hinc
  -- parameter facts
  have hCmax : |signedAmp C N (A.parameter V)| ≤ Cs := by
    rw [abs_signedAmp]
    exact hAup
  have hlast : |signedAmp C N (A.parameter V) - A0c| < rad := by
    have := norm_le_pi_norm (l2Pair C N (A.parameter V) - q) (Fin.last _)
    simp only [Pi.sub_apply, l2Pair, Fin.snoc_last, Real.norm_eq_abs] at this
    exact lt_of_le_of_lt this hclose
  have hnear : |signedAmp C N (A.parameter V) - A0c| < |A0c| :=
    lt_of_lt_of_le hlast (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) hlo)))
  have hδ : |signedAmp C N (A.parameter V) - A0c| < m / (2 * βmax) :=
    lt_of_lt_of_le hlast (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hη1 : ‖(Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V))
      (signedAmp C N (A.parameter V)) : Space (N.factor.ordinaryCount + 1)) -
        D.parameterCenter‖ < M1.pSlack := by
    rw [hM1p]
    exact lt_of_lt_of_le hclose (le_trans (min_le_right _ _) (min_le_left _ _))
  have hη : ‖(Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V))
      (signedAmp C N (A.parameter V)) : Space (N.factor.ordinaryCount + 1)) -
        D.parameterCenter‖ < M.pSlack :=
    lt_of_lt_of_le hclose (min_le_left _ _)
  have hη2 : ‖(Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V))
      (-signedAmp C N (A.parameter V)) : Space (N.factor.ordinaryCount + 1)) -
        D.reverse.parameterCenter‖ < M2.pSlack := by
    rw [hM2p]
    exact ampFlip_dist_lt _ _ q
      (lt_of_lt_of_le hclose (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hslopeC : |signedAmp C N (A.parameter V)| < Cs + 2 := by linarith
  by_cases hshort : (C.sign : ℝ) * logClockAlong P V curve finish -
      (C.sign : ℝ) * logClockAlong P V curve start < Lmax
  · obtain ⟨i, j, hL⟩ := l2_short_cover C N hm1 hc0 hε.le hsm.eps_radius kap A0c hkap hA0 m hm
      hsep βmax hβmax hβ D hDσ hDa hDβ hDκ hDlower hDF M1 Lmax (Lit.short D M1 Lmax hLmax hfit1) Cs Z hZ
      hsm.eps_slope (le_trans hbE hM1amp)
      (lt_of_lt_of_le hbH hM1amp) V hV curve start finish h hCmax hnear hδ
      (by rw [hM1s]; exact hslopeC) hη1 hinc hshort
    exact ⟨_, hmemS i j, hL⟩
  · have hlong : (C.sign : ℝ) * logClockAlong P V curve start + Δ <
        (C.sign : ℝ) * logClockAlong P V curve finish - Δ := by
      have := not_lt.mp hshort
      linarith
    obtain ⟨i, j, hL⟩ := l2_long_cover C N hm1 hc0 hε.le hsm.eps_radius kap A0c hkap hA0 m hm
      hsep βmax hβmax hβ D hDσ hDa hDβ hDκ hDlower hDF M1 M2 M Δ hΔ lib (Lit.comp D M1 M2 Δ M lib hΔ hfit1 hfit2)
      Cs Z hZ hsm.eps_slope (le_trans hbE hM1amp) (lt_of_lt_of_le hbH hM1amp)
      (le_trans hbE hM2amp) (lt_of_lt_of_le hbH hM2amp) hcapE hcapH V hV curve start finish h
      hCmax hnear hδ (by rw [hM1s]; exact hslopeC) (by rw [hM2s]; exact hslopeC)
      (by rw [hMs]; exact hslopeC) hη1 hη2 hη hlong
    exact ⟨_, hmemC i j, hL⟩

#print axioms logSpec_fast_cards
#print axioms l2_cell

end Hilbert16.TerminalAnnuli
