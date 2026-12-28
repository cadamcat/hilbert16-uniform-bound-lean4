import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
/-!
# Constant multiples of band approximations

Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}

/- Proof sketch. For `a` in the support the coefficient of `s.scale κ` is the cast (`CoefTail.cast_fn`) of
`(CoefTail.const _ _ _ 0 κ).mul (s.coef a) _ _`, whose function is `liftedMul` of the
constant `κ` (representatives: every lift, domain everywhere) with the coefficient; its value
is `κ` times the coefficient value. Growth `‖κ‖ G`, remainder `κ` times the remainder
(`jetBound_const_mul`), prefactor `‖κ‖ K`.
Tools: `Re Z_{i,i} ≥ 1` at ready fringe points from `displayedGrowth_point A a
(BandRoom.fringe_subset_belowSide _ hz) hr` with `displayedGrowthThreshold A`
(ExponentialMonomial/DisplayedFamilyGrowth.lean; provenance
`displayedGrowthThreshold_expressions`); thresholds are concatenations of comparison
lists; jet algebra `jetBound_add`, `jetBound_mul`, `jetBound_exp`, `jetBound_const_mul`
(ExponentialMonomial/Pending/JetBound*.lean), `JetBound.mono/of_le`; germ equality of jets
`complexIndependentJet_congr` (ImplicitRoots/Defects.lean) and `representative_jet_eq`
(PacketCalculus/LiftedEvaluation.lean); representatives of sums and products are
`AddRep`s (`liftedAdd`, PacketCalculus/ArithmeticCore.lean; `liftedMul`,
OwningSymbols/LiftedConstants.lean); jets of `W^a` with any loss `δ > 0`:
`transitionWeightJet_family_small_loss` (PacketCalculus/Pending/PolySourceAlgebra.lean),
after identifying `bandWeight` jets with `transitionWeightJet` (ExponentialMonomial/
MonomialEstimates.lean) through `representative_jet_eq` on the band logarithm (both
read `C.logarithm sign i i` at the lift of band `i`, `(E a).logarithm_lift`); a coefficient
outside the support vanishes on its domains (`TailSeries.absent_value`). -/

private theorem scale_support_eq (s : TailSeries C D i hi) (κ : ℂ) :
    (s.scale κ).support = s.support := rfl

private theorem scale_terms_eq (s : TailSeries C D i hi) (κ : ℂ) (c₀ : ℝ) :
    (s.scale κ).terms c₀ = s.terms c₀ := rfl

private theorem scale_coef_fn_eq (s : TailSeries C D i hi) (κ : ℂ) {a : ℝ}
    (ha : a ∈ s.support) (sign : Bool) :
    ((s.scale κ).coef a).fn sign =
      liftedMul (liftedConstant Tag (n + k) κ) ((s.coef a).fn sign) := by
  classical
  simp only [TailSeries.scale, dite_eq_left ha, CoefTail.cast_fn]
  rfl

/-- A representative of a scaled coefficient is a product representative, and its
value is the constant times the original coefficient. -/
private theorem scale_rep_factor (s : TailSeries C D i hi) (κ : ℂ) {a : ℝ}
    (ha : a ∈ s.support) (sign : Bool) (t : Tag) (x : ComplexSpace (n + k))
    (r : RepresentativeAt (((s.scale κ).coef a).fn sign) t x) :
    ∃ r₀ : RepresentativeAt ((s.coef a).fn sign) t x,
      (((s.scale κ).coef a).fn sign).value r.representative =
        fun y => κ * ((s.coef a).fn sign).value r₀.representative y := by
  have hfn := scale_coef_fn_eq s κ ha sign
  revert r
  rw [hfn]
  intro r
  exact ⟨⟨r.representative.repG, r.contains.2,
      r.representative.coherentG.trans r.same_lift⟩, rfl⟩

/-- The constant has a representative at every lift, so a representative of the
original coefficient builds one of the scaled coefficient. -/
private theorem scale_rep_of_orig (s : TailSeries C D i hi) (κ : ℂ) {a : ℝ}
    (ha : a ∈ s.support) (sign : Bool) (t : Tag) (x : ComplexSpace (n + k))
    (r₀ : RepresentativeAt ((s.coef a).fn sign) t x) :
    Nonempty (RepresentativeAt (((s.scale κ).coef a).fn sign) t x) := by
  have hfn := scale_coef_fn_eq s κ ha sign
  rw [hfn]
  exact ⟨{
    representative := {
      lift := t
      repF := t
      repG := r₀.representative
      coherentF := rfl
      coherentG := r₀.same_lift }
    contains := ⟨Set.mem_univ x, r₀.contains⟩
    same_lift := rfl }⟩

private theorem complexIndependentJet_const_mul_on {d : ℕ}
    {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (c : ℂ)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => c * f y) x =
      c * complexIndependentJet word f x := by
  induction word generalizing x with
  | nil => rfl
  | cons slot rest ih =>
      have hlocal : complexIndependentJet rest (fun y => c * f y) =ᶠ[nhds x]
          (fun y => c * complexIndependentJet rest f y) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih hy
      have hdf : DifferentiableAt ℝ (complexIndependentJet rest f) x :=
        ((independentJet_smooth hU hf rest).contDiffAt (hU.mem_nhds hx)).differentiableAt
          (by simp)
      change fderiv ℝ (complexIndependentJet rest (fun y => c * f y)) x
          (Pi.single slot.1 (if slot.2 then Complex.I else 1)) =
        c * fderiv ℝ (complexIndependentJet rest f) x
          (Pi.single slot.1 (if slot.2 then Complex.I else 1))
      rw [hlocal.fderiv_eq, fderiv_const_mul hdf c]
      simp only [smul_apply, smul_eq_mul]

private theorem jetBound_const_mul {d : ℕ} {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : ComplexSpace d} (hx : x ∈ U) (c : ℂ)
    {N : ℕ} {A : ℝ} (hfA : JetBound f x N A) :
    JetBound (fun y => c * f y) x N (‖c‖ * A) := by
  intro w hw
  rw [complexIndependentJet_const_mul_on hU hf c w hx]
  calc
    ‖c * complexIndependentJet w f x‖ =
        ‖c‖ * ‖complexIndependentJet w f x‖ := norm_mul _ _
    _ ≤ ‖c‖ * A := mul_le_mul_of_nonneg_left (hfA w hw) (norm_nonneg c)

private theorem bandWeight_contDiffOn {sign : Bool} {t : Tag} {x : ComplexSpace (n + k)}
    (ρ : RepresentativeAt (C.logarithm sign i i) t x) (a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (bandWeight ρ a)
      ((C.logarithm sign i i).domain ρ.representative) := by
  have hlog : ContDiffOn ℝ (⊤ : ℕ∞)
      ((C.logarithm sign i i).value ρ.representative)
      ((C.logarithm sign i i).domain ρ.representative) :=
    (C.logarithm sign i i).smooth ρ.representative
  -- `simp` rewrites `-a * z` to `-(a * z)` and then no longer matches `bandWeight`.
  unfold bandWeight
  exact ((contDiffOn_const (c := -(a : ℂ))).mul hlog.cexp).cexp

/-- A constant multiple of a band approximation approximates the scaled series. -/
theorem BandApprox.scale {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η c : ℝ} (h : BandApprox A E g s N η c) (κ : ℂ) :
    BandApprox A E (fun a sign z y => κ * g a sign z y) (s.scale κ) N η c := by
  constructor
  · intro a sign z hz
    obtain ⟨U, hU, hx, hg⟩ := h.smooth a sign z hz
    exact ⟨U, hU, hx, (contDiffOn_const (c := κ)).mul hg⟩
  · intro p hp hplt a sign z hz
    have hp' : p ∈ s.support := by simpa [scale_support_eq] using hp
    obtain ⟨r₀⟩ := h.reps p hp' hplt a sign z hz
    exact scale_rep_of_orig s κ hp' sign ((E a).lift sign ⟨i.val + 1, hi⟩)
      ((A.test a).input z) r₀
  · intro p hp hplt
    have hp' : p ∈ s.support := by simpa [scale_support_eq] using hp
    obtain ⟨G, H, hFam, hG⟩ := h.coef_growth p hp' hplt
    refine ⟨‖κ‖ * G, H, hFam, ?_⟩
    intro a sign z hz hready r
    obtain ⟨r₀, hval⟩ := scale_rep_factor s κ hp' sign
      ((E a).lift sign ⟨i.val + 1, hi⟩) ((A.test a).input z) r
    rw [hval]
    exact (jetBound_const_mul
      (((s.coef p).fn sign).domain_open r₀.representative)
      (((s.coef p).fn sign).smooth r₀.representative)
      r₀.contains κ (hG a sign z hz hready r₀)).mono
        (le_of_eq (mul_assoc ‖κ‖ G _).symm)
  · intro c₀ hc₀
    obtain ⟨K, H, hFam, hAp⟩ := h.approx c₀ hc₀
    refine ⟨‖κ‖ * K, H, hFam, ?_⟩
    intro a sign z hz hready ρ r
    have hfac : ∀ (c' : ℝ) (hc' : c' ∈ s.terms c₀),
        ∃ r₀ : RepresentativeAt ((s.coef c').fn sign)
          ((E a).lift sign ⟨i.val + 1, hi⟩) ((A.test a).input z),
          (((s.scale κ).coef c').fn sign).value (r c' hc').representative =
            fun y => κ * ((s.coef c').fn sign).value r₀.representative y :=
      fun c' hc' => by
        have hcsup : c' ∈ s.support := ((TailSeries.mem_terms s c₀ c').mp hc').1
        exact scale_rep_factor s κ hcsup sign _ _ (r c' hc')
    -- `let`, so `choose_spec` mentions `rOrig` by reduction.
    let rOrig : ∀ (c' : ℝ) (hc' : c' ∈ s.terms c₀),
        RepresentativeAt ((s.coef c').fn sign)
          ((E a).lift sign ⟨i.val + 1, hi⟩) ((A.test a).input z) :=
      fun c' hc' => (hfac c' hc').choose
    have hval c' hc' := (hfac c' hc').choose_spec
    let rem : ComplexSpace (n + k) → ℂ := fun y =>
      g a sign z y - ∑ c' ∈ (s.terms c₀).attach,
        bandWeight ρ c'.1 y *
          ((s.coef c'.1).fn sign).value (rOrig c'.1 c'.2).representative y
    have hJB : JetBound rem ((A.test a).input z) N
        (K * Real.exp (-(c₀ - η) *
          (((A.test a).geometry.determination sign i).scale i z).re)) :=
      hAp a sign z hz hready ρ rOrig
    obtain ⟨U, hU, hxU, hg⟩ := h.smooth a sign z hz
    let inter := ⋂ c' ∈ (s.terms c₀).attach,
      ((s.coef c'.1).fn sign).domain (rOrig c'.1 c'.2).representative
    let V := U ∩ (C.logarithm sign i i).domain ρ.representative ∩ inter
    have hVopen : IsOpen V :=
      (hU.inter ((C.logarithm sign i i).domain_open ρ.representative)).inter
        (isOpen_biInter_finset fun c' _ =>
          ((s.coef c'.1).fn sign).domain_open (rOrig c'.1 c'.2).representative)
    have hxV : (A.test a).input z ∈ V := by
      refine ⟨⟨hxU, ρ.contains⟩, ?_⟩
      exact Set.mem_iInter₂.mpr fun c' _ => (rOrig c'.1 c'.2).contains
    have hterm : ∀ c' ∈ (s.terms c₀).attach, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => bandWeight ρ c'.1 y *
          ((s.coef c'.1).fn sign).value (rOrig c'.1 c'.2).representative y) V := by
      intro c' hc'
      refine ((bandWeight_contDiffOn ρ c'.1).mono ?_).mul
        ((((s.coef c'.1).fn sign).smooth (rOrig c'.1 c'.2).representative).mono ?_)
      · intro y hy
        exact hy.1.2
      · intro y hy
        exact Set.mem_iInter₂.mp hy.2 c' hc'
    have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) rem V :=
      (hg.mono (fun y hy => hy.1.1)).sub (ContDiffOn.sum hterm)
    have hfun :
        (fun y => κ * g a sign z y - ∑ c' ∈ ((s.scale κ).terms c₀).attach,
          bandWeight ρ c'.1 y *
            (((s.scale κ).coef c'.1).fn sign).value (r c'.1 c'.2).representative y) =
        (fun y => κ * rem y) := by
      funext y
      have hsum :
          (∑ c' ∈ ((s.scale κ).terms c₀).attach, bandWeight ρ c'.1 y *
              (((s.scale κ).coef c'.1).fn sign).value (r c'.1 c'.2).representative y) =
            κ * ∑ c' ∈ (s.terms c₀).attach, bandWeight ρ c'.1 y *
              ((s.coef c'.1).fn sign).value (rOrig c'.1 c'.2).representative y := by
        calc
          ∑ c' ∈ ((s.scale κ).terms c₀).attach, bandWeight ρ c'.1 y *
              (((s.scale κ).coef c'.1).fn sign).value (r c'.1 c'.2).representative y
            = ∑ c' ∈ (s.terms c₀).attach, bandWeight ρ c'.1 y *
                (((s.scale κ).coef c'.1).fn sign).value (r c'.1 c'.2).representative y :=
              rfl
          _ = ∑ c' ∈ (s.terms c₀).attach, κ * (bandWeight ρ c'.1 y *
                ((s.coef c'.1).fn sign).value (rOrig c'.1 c'.2).representative y) := by
              refine Finset.sum_congr rfl ?_
              intro c' _
              have hv := congrFun (hval c'.1 c'.2) y
              calc
                bandWeight ρ c'.1 y * (((s.scale κ).coef c'.1).fn sign).value
                    (r c'.1 c'.2).representative y
                  = bandWeight ρ c'.1 y * (κ * ((s.coef c'.1).fn sign).value
                      (rOrig c'.1 c'.2).representative y) := by rw [hv]
                _ = κ * (bandWeight ρ c'.1 y * ((s.coef c'.1).fn sign).value
                      (rOrig c'.1 c'.2).representative y) := by ring
          _ = κ * ∑ c' ∈ (s.terms c₀).attach, bandWeight ρ c'.1 y *
                ((s.coef c'.1).fn sign).value (rOrig c'.1 c'.2).representative y := by
              rw [← Finset.mul_sum]
      rw [hsum]
      exact (mul_sub _ _ _).symm
    rw [hfun]
    exact (jetBound_const_mul hVopen hsmooth hxV κ hJB).mono
      (le_of_eq (mul_assoc ‖κ‖ K _).symm)

end Hilbert16.OwningSymbols
