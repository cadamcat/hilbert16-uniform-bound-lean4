import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.ConjAnalytic
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.GenCompLetter
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.GenLayerPathZero
import Hilbert16.TerminalAnnuli.GenMixedArgs
import Hilbert16.TerminalAnnuli.GenMixedLetter
import Hilbert16.TerminalAnnuli.GenMixedShort
import Hilbert16.TerminalAnnuli.GenOLetter
import Hilbert16.TerminalAnnuli.GenOSubarc
import Hilbert16.TerminalAnnuli.L3Amp
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorDef
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3Flat
import Hilbert16.TerminalAnnuli.L3GenAtlas
import Hilbert16.TerminalAnnuli.L3PathBounds
import Hilbert16.TerminalAnnuli.L3PathCalc
import Hilbert16.TerminalAnnuli.L3PathLinks
import Hilbert16.TerminalAnnuli.L3PathODE
import Hilbert16.TerminalAnnuli.L3PathPack
import Hilbert16.TerminalAnnuli.L3ShiftDeriv
import Hilbert16.TerminalAnnuli.L3ZeroCommon
import Hilbert16.TerminalAnnuli.LayerArgsFrom
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LayerTrims
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Straightened letters vanish along actual paths

For a straightening cell of a logarithmic annulus (real-symmetric factor,
state powers as weights, slow set at zero clock powers) with small original
profiles, every short mixed, trimmed one-rate and trimmed mixed letter over
the straightened atlas vanishes along every actual path whose proposed ends
are admitted, provided the slope sign of the cell matches the field
amplitude and the ordinary block lies near the cell center.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The data of a straightening cell of a logarithmic annulus over an atlas. -/
structure L3CellData (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε) where
  S0 : Finset (Fin N.profiles.count)
  T : L3Setup N.factor.ordinaryCount N.profiles.count S0
  hTF : T.F = symmField N.factor.field
  hβ : ∀ j, ((N.profiles.statePower j : ℚ) : ℝ) = T.β j
  ha0 : ∀ j ∈ S0, C.sign * N.profiles.clockPower j = 0
  ε₀ : ℝ
  hε₀ : 0 ≤ ε₀
  hsmall : shiftLip T * (T.βmax * ε₀) ≤ 1 / 2
  nL : ℕ
  nR : ℕ
  L : LogLayerData nL nR S0.card N.profiles.count N.factor.ordinaryCount
  hτs : ∀ s, L.I.τ (.inr (.inr s)) = (S0.orderIsoOfFin rfl s).1
  hLβ : L.I.β = N.profiles.statePower

/-- The oriented clock powers. -/
abbrev l3aq (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε) : Fin N.profiles.count → ℚ :=
  fun j => C.sign * N.profiles.clockPower j

namespace L3CellData

variable {C : LogChartAtlas P} {ε : ℝ} {N : AnnulusData P ε} (Z : L3CellData C N)

/-- The straightened atlas of the cell. -/
abbrev G : GenAtlas P := l3GenAtlas C N.factor.ordinary (annulusChiD N) Z.T Z.ε₀ Z.hε₀ Z.hsmall

/-- The letter parameter of a field over the cell atlas. -/
abbrev par (V : PolynomialVectorField) : Space (genParamCount Z.G
    (k := N.factor.ordinaryCount) (r := N.profiles.count)) :=
  genLayerParam Z.G N.factor.ordinary (signedAmpD C N) (annulusChiD N) V

end L3CellData

/-- Short mixed letters of a cell vanish along actual paths. -/
theorem l3_mx_zero {C : LogChartAtlas P} {ε : ℝ} {N : AnnulusData P ε} (Z : L3CellData C N)
    (hm : N.statePower = 1) (hc : N.clockPower = 0) (hε : ε < N.factor.radius / 2)
    (hs : Z.T.PathSmall ε) {mL mR : ℕ}
    (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)
    (hDa : D.a = (l3aq C N)) (hDβ : D.β = N.profiles.statePower) (hDF : D.factor = Z.T.field)
    (hκ1 : D.κ = 1 ∨ D.κ = -1) (M1 : MixedRoom D.spec) (Lmax : ℝ) (i j : Fin C.count)
    (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (hsgn : 0 < (D.κ : ℝ) * signedAmpD C N (A.parameter V))
    (hord : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 2)) :
    ∀ (γ : ℝ → Plane) (α β : ℝ), α < β →
      (∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s) →
      (∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region) →
      Fin.append (Z.par V) (endpointPair (γ α) (γ β)) ∈
        gMxBase Z.G i j Z.T Z.L (l3aq C N) D M1 Lmax →
      gMxMismatch Z.G i j Z.T Z.L (l3aq C N) D M1 (Fin.append (Z.par V) (endpointPair (γ α) (γ β)))
        = 0 := by
  intro γ α β hαβ hγ hreg hb
  set p := A.parameter V with hp
  set ord := N.factor.ordinary p with hordd
  set χ := annulusChiD N p with hχ
  have hαI : α ∈ Icc α β := left_mem_Icc.mpr hαβ.le
  have hβI : β ∈ Icc α β := right_mem_Icc.mpr hαβ.le
  obtain ⟨hcl, hcr⟩ := l3_clock_links C N Z.T Z.ε₀ Z.hε₀ Z.hsmall i j (signedAmpD C N) V hV
    (γ α) (γ β) (hreg α hαI) (hreg β hβI) hb.1.1.1
  have hinc : (C.sign : ℝ) * logClockAlong P V γ α < (C.sign : ℝ) * logClockAlong P V γ β := by
    have h := (undampedMixedDomain_facts D.spec M1.amp M1.inRad M1.pSlack M1.maxSlope _
      hb.2.1).1
    simp only [gMxBranch, argsFrom_length] at h
    rw [hcl, hcr] at h
    show (C.sign : ℝ) * Real.log (P.coordinate _).1 < (C.sign : ℝ) * Real.log (P.coordinate _).1
    linarith
  obtain ⟨W, hΘL, hΥL, hΘR, hΥR, hphat, hfacts⟩ := l3_path_links C N hm hc hε Z.T Z.hTF Z.hβ
    Z.ha0 hs Z.ε₀ Z.hε₀ Z.hsmall i j Z.L Z.hτs Z.hLβ V hV γ hαβ hγ hreg hinc hord hb.1
  set θα := (C.sign : ℝ) * logClockAlong P V γ α with hθα
  have hθαI : θα ∈ Icc θα ((C.sign : ℝ) * logClockAlong P V γ β) := left_mem_Icc.mpr hinc.le
  have hXα := (hfacts θα hθαI).1
  have hbpos : 0 < Z.T.bAt ord χ (W θα) := by
    have hcurve := Z.T.slowCurve_eq (l3aq C N) N.profiles.statePower Z.hβ Z.ha0 ord χ θα (W θα)
    have hw := L3Setup.curve_mem hs ord hord _ hXα
    rw [← hcurve] at hw
    linarith [Z.T.bAt_ge ord χ (W θα) hw]
  have hκp : 0 < (D.κ : ℝ) * (signedAmpD C N p / Z.T.bAt ord χ (W θα)) := by
    rw [← mul_div_assoc]; exact div_pos hsgn hbpos
  obtain ⟨hκ, hκ'⟩ := kappa_facts D.κ hκ1 _ hκp
  refine gMx_zero_on_path Z.G i j Z.T Z.L (l3aq C N) D M1 Lmax _ ord χ _ _ _ _ _
    (gord_letter Z.G N.factor.ordinary (signedAmpD C N) (annulusChiD N) V _)
    (gchi_letter Z.G N.factor.ordinary (signedAmpD C N) (annulusChiD N) V _)
    hΘL hΥL hΘR hΥR hphat hκ hκ' (by rw [hDF]; exact Z.T.field_zero_one ord hord)
    (fun θ => Z.T.straightState ord χ (W θ)) rfl rfl ?_ hb
  intro θ hθ
  rw [hDF, hDa, hDβ]
  exact (hfacts θ hθ).2.2.1

#print axioms l3_mx_zero

/-- Mixed-trimmed one-rate letters of a cell vanish along actual paths. -/
theorem l3_o_zero {C : LogChartAtlas P} {ε : ℝ} {N : AnnulusData P ε} (Z : L3CellData C N)
    (hm : N.statePower = 1) (hc : N.clockPower = 0) (hε : ε < N.factor.radius / 2)
    (hs : Z.T.PathSmall ε) {mL mR oL oR : ℕ}
    (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)
    (hDa : D.a = l3aq C N) (hDβ : D.β = N.profiles.statePower) (hDF : D.factor = Z.T.field)
    (hκ1 : D.κ = 1 ∨ D.κ = -1) (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec)
    (Δ : ℝ) (hΔ : 0 < Δ)
    (LO : LogLayerData oL oR Z.S0.card N.profiles.count N.factor.ordinaryCount)
    (M : LayerRoom LO.spec) (hF : LayerFit LO (l3aq C N)) (hLOF : LO.factor = Z.T.flatField)
    (hLOβ : LO.I.β = N.profiles.statePower) (hLOκ : LO.I.κ = D.κ)
    (i j : Fin C.count) (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (hsgn : 0 < (D.κ : ℝ) * signedAmpD C N (A.parameter V))
    (hord : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 2)) :
    ∀ (γ : ℝ → Plane) (α β : ℝ), α < β →
      (∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s) →
      (∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region) →
      Fin.append (Z.par V) (endpointPair (γ α) (γ β)) ∈
        gOBase Z.G i j Z.T Z.L (l3aq C N) D M1 M2 Δ LO M →
      gOMismatch Z.G i j Z.T Z.L (l3aq C N) D M1 M2 Δ LO M
        (Fin.append (Z.par V) (endpointPair (γ α) (γ β))) = 0 := by
  intro γ α β hαβ hγ hreg hb
  set p := A.parameter V with hp
  set ord := N.factor.ordinary p with hordd
  set χ := annulusChiD N p with hχ
  have hαI : α ∈ Icc α β := left_mem_Icc.mpr hαβ.le
  have hβI : β ∈ Icc α β := right_mem_Icc.mpr hαβ.le
  obtain ⟨hcl, hcr⟩ := l3_clock_links C N Z.T Z.ε₀ Z.hε₀ Z.hsmall i j (signedAmpD C N) V hV
    (γ α) (γ β) (hreg α hαI) (hreg β hβI) hb.1.1.1.1
  have hinc : (C.sign : ℝ) * logClockAlong P V γ α < (C.sign : ℝ) * logClockAlong P V γ β := by
    have h := hb.2.1
    simp only [mem_preimage, gOMain] at h
    have h2 := layerArgsFrom_length_pos LO M (l3aq C N) _ _ _ _ _ _ h
    rw [hcl, hcr] at h2
    show (C.sign : ℝ) * Real.log (P.coordinate _).1 < (C.sign : ℝ) * Real.log (P.coordinate _).1
    linarith
  obtain ⟨W, hΘL, hΥL, hΘR, hΥR, hphat, hfacts⟩ := l3_path_links C N hm hc hε Z.T Z.hTF Z.hβ
    Z.ha0 hs Z.ε₀ Z.hε₀ Z.hsmall i j Z.L Z.hτs Z.hLβ V hV γ hαβ hγ hreg hinc hord hb.1.1
  set θα := (C.sign : ℝ) * logClockAlong P V γ α with hθα
  have hθαI : θα ∈ Icc θα ((C.sign : ℝ) * logClockAlong P V γ β) := left_mem_Icc.mpr hinc.le
  have hXα := (hfacts θα hθαI).1
  have hbpos : 0 < Z.T.bAt ord χ (W θα) := by
    have hcurve := Z.T.slowCurve_eq (l3aq C N) N.profiles.statePower Z.hβ Z.ha0 ord χ θα (W θα)
    have hw := L3Setup.curve_mem hs ord hord _ hXα
    rw [← hcurve] at hw
    linarith [Z.T.bAt_ge ord χ (W θα) hw]
  have hκp : 0 < (D.κ : ℝ) * (signedAmpD C N p / Z.T.bAt ord χ (W θα)) := by
    rw [← mul_div_assoc]; exact div_pos hsgn hbpos
  obtain ⟨hκ, hκ'⟩ := kappa_facts D.κ hκ1 _ hκp
  have hκO : (LO.I.κ : ℝ) * |signedAmpD C N p / Z.T.bAt ord χ (W θα)| =
      signedAmpD C N p / Z.T.bAt ord χ (W θα) := by rw [hLOκ]; exact hκ
  refine gO_zero_on_path Z.G i j Z.T Z.L (l3aq C N) D M1 M2 Δ LO M hΔ hF _ ord χ _ _ _ _ _
    (gord_letter Z.G N.factor.ordinary (signedAmpD C N) (annulusChiD N) V _)
    (gchi_letter Z.G N.factor.ordinary (signedAmpD C N) (annulusChiD N) V _)
    hΘL hΥL hΘR hΥR hphat hκ hκ' hκO (by rw [hDF]; exact Z.T.field_zero_one ord hord)
    (fun θ => Z.T.straightState ord χ (W θ)) rfl rfl ?_ ?_ hb
  · intro θ hθ
    rw [hDF, hDa, hDβ]
    exact (hfacts θ hθ).2.2.1
  · intro θ hθ
    rw [hLOF, hLOβ]
    show HasDerivAt _ (_ * Z.T.flatField.realValue _) θ
    rw [(hfacts θ hθ).2.2.2]
    exact (hfacts θ hθ).2.2.1

/-- Trimmed mixed letters of a cell vanish along actual paths. -/
theorem l3_m_zero {C : LogChartAtlas P} {ε : ℝ} {N : AnnulusData P ε} (Z : L3CellData C N)
    (hm : N.statePower = 1) (hc : N.clockPower = 0) (hε : ε < N.factor.radius / 2)
    (hs : Z.T.PathSmall ε) {mL mR : ℕ}
    (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)
    (hDa : D.a = l3aq C N) (hDβ : D.β = N.profiles.statePower) (hDF : D.factor = Z.T.field)
    (hκ1 : D.κ = 1 ∨ D.κ = -1) (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec)
    (ΔW κr : ℝ) (hΔW : 0 < ΔW) (M : MixedRoom D.spec) (Tmax : ℝ)
    (i j : Fin C.count) (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (hsgn : 0 < (D.κ : ℝ) * signedAmpD C N (A.parameter V))
    (hord : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 2)) :
    ∀ (γ : ℝ → Plane) (α β : ℝ), α < β →
      (∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s) →
      (∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region) →
      Fin.append (Z.par V) (endpointPair (γ α) (γ β)) ∈
        gMBase Z.G i j Z.T Z.L (l3aq C N) D M1 M2 ΔW κr M Tmax →
      gMMismatch Z.G i j Z.T Z.L (l3aq C N) D M1 M2 ΔW κr M
        (Fin.append (Z.par V) (endpointPair (γ α) (γ β))) = 0 := by
  intro γ α β hαβ hγ hreg hb
  set p := A.parameter V with hp
  set ord := N.factor.ordinary p with hordd
  set χ := annulusChiD N p with hχ
  have hαI : α ∈ Icc α β := left_mem_Icc.mpr hαβ.le
  have hβI : β ∈ Icc α β := right_mem_Icc.mpr hαβ.le
  obtain ⟨hcl, hcr⟩ := l3_clock_links C N Z.T Z.ε₀ Z.hε₀ Z.hsmall i j (signedAmpD C N) V hV
    (γ α) (γ β) (hreg α hαI) (hreg β hβI) hb.1.1.1.1.1
  have hinc : (C.sign : ℝ) * logClockAlong P V γ α < (C.sign : ℝ) * logClockAlong P V γ β := by
    have h := (undampedMixedDomain_facts D.spec M.amp M.inRad M.pSlack M.maxSlope _ hb.2.1).1
    simp only [gMCompArgs, argsFrom_length] at h
    rw [hcl, hcr] at h
    have hΔt : 0 < gTrim Z.G i Z.T Z.L (l3aq C N) ΔW κr
        (Fin.append (Z.par V) (endpointPair (γ α) (γ β))) := div_pos hΔW hb.1.1.2
    show (C.sign : ℝ) * Real.log (P.coordinate _).1 < (C.sign : ℝ) * Real.log (P.coordinate _).1
    linarith
  obtain ⟨W, hΘL, hΥL, hΘR, hΥR, hphat, hfacts⟩ := l3_path_links C N hm hc hε Z.T Z.hTF Z.hβ
    Z.ha0 hs Z.ε₀ Z.hε₀ Z.hsmall i j Z.L Z.hτs Z.hLβ V hV γ hαβ hγ hreg hinc hord hb.1.1.1
  set θα := (C.sign : ℝ) * logClockAlong P V γ α with hθα
  have hθαI : θα ∈ Icc θα ((C.sign : ℝ) * logClockAlong P V γ β) := left_mem_Icc.mpr hinc.le
  have hXα := (hfacts θα hθαI).1
  have hbpos : 0 < Z.T.bAt ord χ (W θα) := by
    have hcurve := Z.T.slowCurve_eq (l3aq C N) N.profiles.statePower Z.hβ Z.ha0 ord χ θα (W θα)
    have hw := L3Setup.curve_mem hs ord hord _ hXα
    rw [← hcurve] at hw
    linarith [Z.T.bAt_ge ord χ (W θα) hw]
  have hκp : 0 < (D.κ : ℝ) * (signedAmpD C N p / Z.T.bAt ord χ (W θα)) := by
    rw [← mul_div_assoc]; exact div_pos hsgn hbpos
  obtain ⟨hκ, hκ'⟩ := kappa_facts D.κ hκ1 _ hκp
  refine gM_zero_on_path Z.G i j Z.T Z.L (l3aq C N) D M1 M2 ΔW κr M Tmax hΔW _ ord χ _ _ _ _ _
    (gord_letter Z.G N.factor.ordinary (signedAmpD C N) (annulusChiD N) V _)
    (gchi_letter Z.G N.factor.ordinary (signedAmpD C N) (annulusChiD N) V _)
    hΘL hΥL hΘR hΥR hphat hκ hκ' (by rw [hDF]; exact Z.T.field_zero_one ord hord)
    (fun θ => Z.T.straightState ord χ (W θ)) rfl rfl ?_ hb
  intro θ hθ
  rw [hDF, hDa, hDβ]
  exact (hfacts θ hθ).2.2.1

#print axioms l3_o_zero
#print axioms l3_m_zero

end Hilbert16.TerminalAnnuli
