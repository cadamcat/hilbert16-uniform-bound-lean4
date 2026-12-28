import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.AmbientJetProducts
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
/-!
# Band approximation of a later-band function

Source: 04-calculus.tex:315–354.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}

/- Proof sketch. `later y` has support `{0}` and coefficient `y` (cast along `childPrefix_zero`, same
function) at `0`. For a cutoff `c₀ > 0` the terms are `{0}`, `W^0 = 1`, and the remainder
is `repValue (y.fn sign) _ _ - (value of any representative at the same lift)`, which
vanishes near the point (`LiftedFunction.overlap`), so all its jets vanish. For `c₀ ≤ 0`
there are no terms and the growth bound `G e^{η Y} ≤ G e^{-(c₀ - η) Y}` (`Y ≥ 0`) applies.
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

private theorem scaleRe_pos {P : FreePath F} (G : AngularGeometry P) {sign : Bool}
    {j i : Fin m} {z : ℂ} (hji : j ≤ i) (hz : z ∈ (G.room sign j).domain) :
    0 < ((G.determination sign j).scale i z).re := by
  have href := G.reference_positive sign j i z.re hz.1
  have hpositive : 0 < P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact hpositive.trans_le (G.retained_buffer sign j i z hji hz)

private theorem later_growth_le {G η c₀ Y : ℝ} (hG0 : 0 ≤ G) (hle : c₀ ≤ 0) (hY : 0 ≤ Y) :
    G * Real.exp (η * Y) ≤ max G 0 * Real.exp (-(c₀ - η) * Y) := by
  rw [max_eq_left hG0]
  refine mul_le_mul_of_nonneg_left ?_ hG0
  refine Real.exp_le_exp.mpr ?_
  have hnonneg : 0 ≤ (-c₀) * Y := mul_nonneg (neg_nonneg.mpr hle) hY
  have hstep : η * Y ≤ η * Y + (-c₀) * Y := le_add_of_nonneg_right hnonneg
  have hrew : η * Y + (-c₀) * Y = -(c₀ - η) * Y := by
    rw [← add_mul]
    have hcoe : η + -c₀ = -(c₀ - η) := by
      rw [← sub_eq_add_neg, ← neg_sub]
    rw [hcoe]
  exact le_of_le_of_eq hstep hrew

private theorem later_coef_zero_fn (y : CoefTail C D ⟨i.val + 1, hi⟩ 0) :
    ((TailSeries.later y).coef 0).fn = y.fn := by
  simp only [TailSeries.later]
  exact CoefTail.cast_fn _ y

private theorem bandWeight_zero {sign : Bool} {lift : Tag} {x : ComplexSpace (n + k)}
    (ρ : RepresentativeAt (C.logarithm sign i i) lift x) :
    bandWeight ρ (0 : ℝ) = fun _ => (1 : ℂ) := by
  funext t
  unfold bandWeight
  rw [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]

/-- Transport of a representative along an equality of lifted functions. -/
private def repTransport {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g) {t : Tag}
    {x : ComplexSpace d} (r : RepresentativeAt g t x) : RepresentativeAt f t x :=
  h ▸ r

private theorem repTransport_value {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g) {t : Tag}
    {x : ComplexSpace d} (r : RepresentativeAt g t x) :
    f.value (repTransport h r).representative = g.value r.representative := by
  subst h
  rfl

/-- A band-`(i+1)` function read at the lift of band `i + 1` is approximated by its
series of order zero. -/
theorem bandApprox_later (y : CoefTail C D ⟨i.val + 1, hi⟩ 0) {N : ℕ} {η c : ℝ} (hη : 0 ≤ η)
    (hreps : ∀ a sign z, z ∈ bandFringe A E a sign i →
      Nonempty (RepresentativeAt (y.fn sign) ((E a).lift sign ⟨i.val + 1, hi⟩)
        ((A.test a).input z)))
    (hgrowth : ∃ (G : ℝ) (H : RateThreshold m), FamilyThreshold A H ∧
      ∀ a sign z, z ∈ bandFringe A E a sign i → H.Ready (A.test a).path z.re →
        ∀ r : RepresentativeAt (y.fn sign) ((E a).lift sign ⟨i.val + 1, hi⟩) ((A.test a).input z),
          JetBound ((y.fn sign).value r.representative) ((A.test a).input z) N
            (G * Real.exp (η * (((A.test a).geometry.determination sign i).scale i z).re))) :
    BandApprox A E (fun a sign z => repValue (y.fn sign) ((E a).lift sign ⟨i.val + 1, hi⟩)
      ((A.test a).input z)) (TailSeries.later y) N η c := by
  classical
  obtain ⟨G, H, hFam, hG⟩ := hgrowth
  refine ⟨?smooth, ?reps, ?coef_growth, ?approx⟩
  · intro a sign z hz
    have hne := hreps a sign z hz
    have hg : repValue (y.fn sign) ((E a).lift sign ⟨i.val + 1, hi⟩)
        ((A.test a).input z) = (y.fn sign).value hne.some.representative := by
      simp only [repValue, dite_eq_left hne]
    refine ⟨(y.fn sign).domain hne.some.representative, (y.fn sign).domain_open _,
      hne.some.contains, ?_⟩
    rw [hg]
    exact (y.fn sign).smooth _
  · intro c₀ hc _hlt a sign z hz
    have hc0 : c₀ = 0 := Set.mem_singleton_iff.mp hc
    subst hc0
    rw [later_coef_zero_fn y]
    exact hreps a sign z hz
  · intro c₀ hc _hlt
    have hc0 : c₀ = 0 := Set.mem_singleton_iff.mp hc
    subst hc0
    refine ⟨G, H, hFam, ?_⟩
    intro a sign z hz hr r
    revert r
    rw [later_coef_zero_fn y]
    intro r
    exact hG a sign z hz hr r
  · intro c₀ hc₀
    by_cases hpos : 0 < c₀
    · refine ⟨0, H, hFam, ?_⟩
      intro a sign z hz _hr ρ r
      have hmem : (0 : ℝ) ∈ (TailSeries.later y).terms c₀ :=
        (TailSeries.mem_terms _ _ _).mpr ⟨Set.mem_singleton _, hpos⟩
      have hne := hreps a sign z hz
      have hfn : y.fn sign = ((TailSeries.later y).coef 0).fn sign :=
        (congr_fun (later_coef_zero_fn y) sign).symm
      let rY : RepresentativeAt (y.fn sign) ((E a).lift sign ⟨i.val + 1, hi⟩)
          ((A.test a).input z) := repTransport hfn (r 0 hmem)
      let U := (y.fn sign).domain hne.some.representative ∩
        (y.fn sign).domain rY.representative
      have hU : IsOpen U :=
        ((y.fn sign).domain_open _).inter ((y.fn sign).domain_open _)
      have hxU : (A.test a).input z ∈ U := ⟨hne.some.contains, rY.contains⟩
      have hf : ContDiffOn ℝ (⊤ : ℕ∞)
          ((y.fn sign).value hne.some.representative) U :=
        ((y.fn sign).smooth _).mono Set.inter_subset_left
      have hg : ContDiffOn ℝ (⊤ : ℕ∞)
          ((y.fn sign).value rY.representative) U :=
        ((y.fn sign).smooth _).mono Set.inter_subset_right
      have hsum (t : ComplexSpace (n + k)) :
          (∑ c' ∈ ((TailSeries.later y).terms c₀).attach,
            bandWeight ρ c'.1 t *
              (((TailSeries.later y).coef c'.1).fn sign).value
                (r c'.1 c'.2).representative t) =
            bandWeight ρ 0 t *
              (((TailSeries.later y).coef 0).fn sign).value
                (r 0 hmem).representative t := by
        rw [Finset.sum_eq_single_of_mem (a := ⟨(0 : ℝ), hmem⟩) (h := Finset.mem_attach _ _)]
        intro b _hb hne_b
        exfalso
        exact hne_b (Subtype.ext (Set.mem_singleton_iff.mp
          ((TailSeries.mem_terms (TailSeries.later y) c₀ b.1).mp b.2).1))
      have hfun : (fun t => repValue (y.fn sign) ((E a).lift sign ⟨i.val + 1, hi⟩)
            ((A.test a).input z) t -
          ∑ c' ∈ ((TailSeries.later y).terms c₀).attach,
            bandWeight ρ c'.1 t *
              (((TailSeries.later y).coef c'.1).fn sign).value
                (r c'.1 c'.2).representative t) =
          fun t => (y.fn sign).value hne.some.representative t -
            (y.fn sign).value rY.representative t := by
        funext t
        rw [hsum t, congr_fun (bandWeight_zero ρ) t, one_mul,
          ← congr_fun (repTransport_value hfn (r 0 hmem)) t]
        simp only [repValue, dite_eq_left hne]
        rfl
      intro w hw
      rw [hfun, independentJet_sub hU hf hg w hxU,
        representative_jet_eq (y.fn sign) hne.some rY w]
      simp only [sub_self, norm_zero, zero_mul]
      exact le_rfl
    · have hle : c₀ ≤ 0 := not_lt.mp hpos
      refine ⟨max G 0, H, hFam, ?_⟩
      intro a sign z hz hr ρ r
      have hne := hreps a sign z hz
      have hzdom : z ∈ ((A.test a).geometry.room sign i).domain :=
        BandRoom.belowSide_subset_domain _
          (BandRoom.fringe_subset_belowSide _ hz.1)
      have hY : 0 ≤ (((A.test a).geometry.determination sign i).scale i z).re :=
        (scaleRe_pos (A.test a).geometry (j := i) (i := i) le_rfl hzdom).le
      have hsum0 (t : ComplexSpace (n + k)) :
          (∑ c' ∈ ((TailSeries.later y).terms c₀).attach,
            bandWeight ρ c'.1 t *
              (((TailSeries.later y).coef c'.1).fn sign).value
                (r c'.1 c'.2).representative t) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro c' _hc
        exfalso
        have htm := (TailSeries.mem_terms (TailSeries.later y) c₀ c'.1).mp c'.2
        have hc0 : c'.1 = 0 := Set.mem_singleton_iff.mp htm.1
        have hlt : (0 : ℝ) < c₀ := by simpa [hc0] using htm.2
        exact lt_irrefl _ (hlt.trans_le hle)
      have hfun : (fun t => repValue (y.fn sign) ((E a).lift sign ⟨i.val + 1, hi⟩)
            ((A.test a).input z) t -
          ∑ c' ∈ ((TailSeries.later y).terms c₀).attach,
            bandWeight ρ c'.1 t *
              (((TailSeries.later y).coef c'.1).fn sign).value
                (r c'.1 c'.2).representative t) =
          (y.fn sign).value hne.some.representative := by
        funext t
        rw [hsum0 t, sub_zero]
        simp only [repValue, dite_eq_left hne]
      have hJB := hG a sign z hz hr hne.some
      have hG0 : 0 ≤ G :=
        nonneg_of_mul_nonneg_left (JetBound.nonneg hJB) (Real.exp_pos _)
      rw [hfun]
      exact JetBound.mono (later_growth_le hG0 hle hY) hJB

end Hilbert16.OwningSymbols
