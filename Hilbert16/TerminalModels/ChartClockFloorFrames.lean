import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame4
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.StateBins
import Hilbert16.TerminalModels.ChartClockBounds
import Hilbert16.TerminalModels.ChartClockBoxes
import Hilbert16.TerminalModels.ChartClockFloorBoxes
import Hilbert16.TerminalModels.ChartClockFloors
import Hilbert16.TerminalModels.RatioClockBands
import Hilbert16.TerminalModels.TerminalStateBinPieces
/-! # A frame for negative nozero boxes before the later tolerance

The original exponents, factor radius, analytic bound, and nozero constant
determine one frame. State bins of width `η` then place the upper-ratio
band and the zero-floor piece inside that frame. Bin centers may depend on
`η`. The nonsmall contact charts are not included.
Source: 09-subdivision.tex:113–146,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem exists_terminalBox_nozero_frame {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (c : ℝ) (hc : 0 < c) :
    ∃ F : TerminalAnalyticFrame, N.profiles.FitsFrame F ∧ N.factor.FitsFrame F ∧
      N.clockPower ∈ F.clockPowers ∧ F.regularMargin = c := by
  refine ⟨{
      clockPowers := {N.clockPower}
      statePowers := ∅
      profilePowers := (Finset.univ : Finset (Fin N.profiles.count)).image
        fun j => (N.profiles.clockPower j, N.profiles.statePower j)
      profileCountBound := N.profiles.count
      argumentCountBound := N.factor.ordinaryCount + N.profiles.count + 1
      analyticBound := N.factor.field.bound
      analyticBound_positive := N.factor.field.bound_positive
      room := N.factor.radius
      room_positive := N.factor.radius_positive
      regularMargin := c
      regularMargin_positive := hc
      rateMargin := 1
      rateMargin_positive := by norm_num }, ?_, ?_, ?_, rfl⟩
  · exact ⟨le_rfl, fun j => Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
  · exact ⟨le_rfl, le_rfl, le_rfl⟩
  · exact Finset.mem_singleton_self _

private theorem stateBin_nozero_fits {Q : ScalarIdentityPiece A} {η : ℝ}
    {F : TerminalAnalyticFrame} (N : TerminalBoxForm Q η)
    (hprofiles : N.profiles.FitsFrame F) (hfactor : N.factor.FitsFrame F)
    (hclock : N.clockPower ∈ F.clockPowers) (c : ℝ) (hc : F.regularMargin = c)
    (hbound : ∀ x ∈ Q.region,
      c ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (Q.coordinate x).1 1)
        (Q.coordinate x).2|)
    (D : ScalarPieceSubdivision Q) (k : Fin D.count)
    (hcoord : (D.piece k).coordinate = Q.coordinate)
    (hscalar : (D.piece k).scalar = Q.scalar) (center : ℝ)
    (hclose : ∀ x ∈ (D.piece k).region,
      |((D.piece k).coordinate x).2 - center| < η) :
    ∃ N' : TerminalBoxForm (D.piece k) η, N'.FitsFrame F :=
  ⟨terminalBoxForm_restrict (D.subset k) hcoord hscalar N,
    terminalBox_subpiece_nozero_fits N (D.subset k) hcoord hscalar
      hprofiles hfactor hclock (fun _ => center) hclose (le_of_eq hc) hbound⟩

theorem exists_profile_free_nozero_bin_frame {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hcount : N.profiles.count = 0)
    (c : ℝ) (hc : 0 < c)
    (hbound : ∀ x ∈ P.region,
      c ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|) :
    ∃ F : TerminalAnalyticFrame, ∀ η : ℝ, 0 < η → η ≤ ε →
      ∃ D : ScalarPieceSubdivision P, ∀ k,
        (P.HasLiteralChartAtlas → (D.piece k).HasLiteralChartAtlas) ∧
        ∃ center : ℝ,
          (∀ x ∈ (D.piece k).region, |((D.piece k).coordinate x).2 - center| < η) ∧
            ∃ N' : TerminalBoxForm (D.piece k) η, N'.FitsFrame F := by
  obtain ⟨F, hprofiles, hfactor, hclock, hmargin⟩ :=
    exists_terminalBox_nozero_frame N c hc
  refine ⟨F, ?_⟩
  intro η hη _hηε
  let Nη : TerminalBoxForm P η :=
    terminalBoxForm_shrink_nozero (fun _ hx => hx) rfl rfl N
      (fun _ _ j => (Fin.cast hcount j).elim0) ⟨c, hc, hbound⟩
  obtain ⟨D, hD⟩ := exists_terminalBox_stateBinSubdivision Nη hη
  refine ⟨D, ?_⟩
  intro k
  obtain ⟨center, hpiece, hclose, -⟩ := hD k
  have hcoord : (D.piece k).coordinate = P.coordinate := by
    rw [hpiece]
    rfl
  have hscalar : (D.piece k).scalar = P.scalar := by
    rw [hpiece]
    rfl
  refine ⟨fun hatlas => hatlas.mono (D.subset k) (fun x _ => congrFun hcoord x),
    center, hclose, stateBin_nozero_fits Nη hprofiles hfactor hclock c hmargin hbound
      D k hcoord hscalar center hclose⟩

theorem exists_negative_upper_bin_frame {P : ScalarIdentityPiece A} {ε : ℝ}
    (hε : 0 < ε) (N : TerminalBoxForm P ε)
    (hneg : ∀ j, (N.profiles.clockPower j : ℝ) < 0)
    (c : ℝ) (hc : 0 < c)
    (hbound : ∀ x ∈ P.region,
      c ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|)
    (hne : 0 < N.profiles.count) :
    ∃ F : TerminalAnalyticFrame, ∀ η : ℝ, 0 < η → η ≤ ε →
      ∃ θ : ℝ, 0 < θ ∧ 1 ≤ θ ∧
        ∃ D : ScalarPieceSubdivision
          (upperClockPiece P (chartClockFloor_positive_definable P) θ),
          ∀ k, ∃ center : ℝ,
            (∀ x ∈ (D.piece k).region,
              |((D.piece k).coordinate x).2 - center| < η) ∧
              ∃ N' : TerminalBoxForm (D.piece k) η, N'.FitsFrame F := by
  obtain ⟨F, hprofiles, hfactor, hclock, hmargin⟩ :=
    exists_terminalBox_nozero_frame N c hc
  refine ⟨F, ?_⟩
  intro η hη hηε
  obtain ⟨θ, hθ0, hθ⟩ := exists_negative_profile_ratio N.profiles hε hη hne
  have hθ1 : 1 ≤ θ :=
    le_trans (smallness_ratio_ge_one hε hη hηε (hneg ⟨0, hne⟩)) (hθ ⟨0, hne⟩)
  let Q := upperClockPiece P (chartClockFloor_positive_definable P) θ
  let Nup : TerminalBoxForm Q η :=
    terminalBoxForm_shrink_nozero (fun _ hx => hx.1) rfl rfl N
      (fun x hx j => terminalBox_profiles_small_on_upper hε hη N hneg
        (chartClockFloor_positive_definable P) (fun _ hp => hp.2)
        (fun _ hp j => terminalBox_chartClock_negative_profile_bound N hneg hp j) hθ x hx j)
      ⟨c, hc, hbound⟩
  obtain ⟨D, hD⟩ := exists_terminalBox_stateBinSubdivision Nup hη
  refine ⟨θ, hθ0, hθ1, D, ?_⟩
  intro k
  obtain ⟨center, hpiece, hclose, -⟩ := hD k
  have hcoord : (D.piece k).coordinate =
      (upperClockPiece P (chartClockFloor_positive_definable P) θ).coordinate := by
    rw [hpiece]
    rfl
  have hscalar : (D.piece k).scalar =
      (upperClockPiece P (chartClockFloor_positive_definable P) θ).scalar := by
    rw [hpiece]
    rfl
  refine ⟨center, hclose, stateBin_nozero_fits Nup hprofiles hfactor hclock c hmargin
    (fun x hx => hbound x hx.1) D k hcoord hscalar center hclose⟩

theorem exists_negative_zero_floor_bin_frame {P : ScalarIdentityPiece A} {ε : ℝ}
    (hε : 0 < ε) (N : TerminalBoxForm P ε)
    (hneg : ∀ j, (N.profiles.clockPower j : ℝ) < 0)
    (c : ℝ) (hc : 0 < c)
    (hbound : ∀ x ∈ P.region,
      c ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|) :
    ∃ F : TerminalAnalyticFrame, ∀ η : ℝ, 0 < η →
      ∃ D : ScalarPieceSubdivision
        (chartParameterPiece P (chartClockZeroFloorBase_definable P)),
        ∀ k, ∃ center : ℝ,
          (∀ x ∈ (D.piece k).region,
            |((D.piece k).coordinate x).2 - center| < η) ∧
            ∃ N' : TerminalBoxForm (D.piece k) η, N'.FitsFrame F := by
  obtain ⟨F, hprofiles, hfactor, hclock, hmargin⟩ :=
    exists_terminalBox_nozero_frame N c hc
  refine ⟨F, ?_⟩
  intro η hη
  let Q0 := chartParameterPiece P (chartClockZeroFloorBase_definable P)
  let N0 : TerminalBoxForm Q0 η :=
    terminalBoxForm_shrink_nozero (fun _ hx => hx.1) rfl rfl N
      (fun x hx j => by
        rw [terminalBox_profile_zero_on_zero_floor hε N hneg hx.2 j, abs_zero]
        exact hη)
      ⟨c, hc, hbound⟩
  obtain ⟨D, hD⟩ := exists_terminalBox_stateBinSubdivision N0 hη
  refine ⟨D, ?_⟩
  intro k
  obtain ⟨center, hpiece, hclose, -⟩ := hD k
  have hcoord : (D.piece k).coordinate =
      (chartParameterPiece P (chartClockZeroFloorBase_definable P)).coordinate := by
    rw [hpiece]
    rfl
  have hscalar : (D.piece k).scalar =
      (chartParameterPiece P (chartClockZeroFloorBase_definable P)).scalar := by
    rw [hpiece]
    rfl
  refine ⟨center, hclose, stateBin_nozero_fits N0 hprofiles hfactor hclock c hmargin
    (fun x hx => hbound x hx.1) D k hcoord hscalar center hclose⟩

#print axioms exists_terminalBox_nozero_frame
#print axioms exists_profile_free_nozero_bin_frame
#print axioms exists_negative_upper_bin_frame
#print axioms exists_negative_zero_floor_bin_frame

end Hilbert16.TerminalModels
