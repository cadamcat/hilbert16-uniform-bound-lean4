import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Pending.ChartImageNhds
import Hilbert16.PowerAnnuli.PieceCut
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DerivativeDefinability
import Hilbert16.Preparation.Statements
/-!
# Cutting a piece at two levels of a subanalytic quantity

For a definable quantity `g` on a piece, continuous on physical fibers and
locally constant near no fiber point, and two levels `c < q`, the sets
`g < c`, `c < g < q` and `g > q` cut the piece; they are open in every
physical fiber, definable, and dense in every fiber of the piece. Letters for
the subarcs staying in each of the three ranges therefore give cut catalogs.
A quantity that changes whenever the chart clock changes at fixed chart state
is locally constant near no fiber point, since the chart maps neighbourhoods
to neighbourhoods.
Source: 10-terminal.tex:9-19, 350-360, 1135-1145.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Filter Topology Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A quantity on a piece takes other values arbitrarily near every fiber
point. -/
def VariesOnFibers (P : ScalarIdentityPiece A) (g : Space (a + 2) → ℝ) : Prop :=
  ∀ p z, Fin.append p (planeCoordinates z) ∈ P.region → ∀ o ∈ 𝓝 z, ∃ w ∈ o,
    Fin.append p (planeCoordinates w) ∈ P.region ∧
      g (Fin.append p (planeCoordinates w)) ≠ g (Fin.append p (planeCoordinates z))

/-- A quantity that changes whenever the chart clock changes at fixed chart
state varies on fibers. -/
theorem variesOnFibers_of_clock (P : ScalarIdentityPiece A) (g : Space (a + 2) → ℝ)
    (hg : ∀ p z w, Fin.append p (planeCoordinates z) ∈ P.region →
      Fin.append p (planeCoordinates w) ∈ P.region →
      (P.coordinate (Fin.append p (planeCoordinates w))).2 =
        (P.coordinate (Fin.append p (planeCoordinates z))).2 →
      (P.coordinate (Fin.append p (planeCoordinates w))).1 ≠
        (P.coordinate (Fin.append p (planeCoordinates z))).1 →
      g (Fin.append p (planeCoordinates w)) ≠ g (Fin.append p (planeCoordinates z))) :
    VariesOnFibers P g := by
  intro p z hz o ho
  set f := fun w : Plane => P.coordinate (Fin.append p (planeCoordinates w)) with hf
  have ho' : o ∩ {w : Plane | Fin.append p (planeCoordinates w) ∈ P.region} ∈ 𝓝 z :=
    inter_mem ho ((P.region_fiber_open p).mem_nhds hz)
  have him := chart_image_mem_nhds P p hz ho'
  obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.mp him
  have hmem : ((f z).1 + s / 2, (f z).2) ∈ Metric.ball (f z) s := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [add_sub_cancel_left, sub_self, abs_zero]
    rw [abs_of_pos (by positivity)]
    exact max_lt (by linarith) hs
  obtain ⟨w, ⟨hwo, hw⟩, hfw⟩ := hball hmem
  refine ⟨w, hwo, hw, hg p z w hz hw ?_ ?_⟩
  · have := congrArg Prod.snd hfw
    simpa [hf] using this
  · have := congrArg Prod.fst hfw
    simp only [hf] at this
    rw [this]
    intro h
    linarith

/-- Two-level ranges of a real quantity. -/
def twoLevelRanges (c q : ℝ) : Fin 3 → Set ℝ := ![Iio c, Ioo c q, Ioi q]

theorem twoLevelRanges_open (c q : ℝ) (l : Fin 3) : IsOpen (twoLevelRanges c q l) := by
  fin_cases l
  · exact isOpen_Iio
  · exact isOpen_Ioo
  · exact isOpen_Ioi

/-- The part of a piece where a definable quantity lies in a two-level range
is definable. -/
theorem twoLevel_definable {P : ScalarIdentityPiece A} {g : Space (a + 2) → ℝ}
    (hg : Preparation.GloballySubanalyticOn P.region g) (c q : ℝ) (l : Fin 3) :
    Preparation.GloballySubanalytic (P.region ∩ {x | g x ∈ twoLevelRanges c q l}) := by
  have hlt : ∀ r : ℝ, Preparation.GloballySubanalytic (P.region ∩ {x | g x < r}) := by
    intro r
    have h := ((Preparation.GloballySubanalyticOn.const P.region_definable r).sub hg
      P.region_definable).positive
    convert h using 1
    ext x
    simp [sub_pos]
  have hgt : ∀ r : ℝ, Preparation.GloballySubanalytic (P.region ∩ {x | r < g x}) := by
    intro r
    have h := (hg.sub (Preparation.GloballySubanalyticOn.const P.region_definable r)
      P.region_definable).positive
    convert h using 1
    ext x
    simp [sub_pos]
  fin_cases l
  · simpa [twoLevelRanges] using hlt c
  · convert (hgt c).inter (hlt q) using 1
    ext x
    simp only [twoLevelRanges, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      mem_inter_iff, mem_setOf_eq, mem_Ioo]
    tauto
  · simpa [twoLevelRanges] using hgt q

/-- Cutting at two levels of a definable quantity that is continuous and
varies on fibers gives cut catalogs, once the subarcs staying in each range
are covered. Source: 10-terminal.tex:9-19, 350-360, 1135-1145. -/
theorem cutCatalogs_of_two_levels {P : ScalarIdentityPiece A} (g : Space (a + 2) → ℝ)
    (hcont : ∀ p, ContinuousOn (fun z : Plane => g (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region})
    (hdef : Preparation.GloballySubanalyticOn P.region g) (hvar : VariesOnFibers P g)
    {c q : ℝ} (hcq : c < q)
    (h₁ : CoversClass P (StaysIn (A := A) {x | g x < c}))
    (h₂ : CoversClass P (StaysIn (A := A) {x | c < g x ∧ g x < q}))
    (h₃ : CoversClass P (StaysIn (A := A) {x | q < g x})) : CutCatalogs P := by
  set T := twoLevelRanges c q with hT
  have hfib : ∀ l p, IsOpen {z : Plane |
      Fin.append p (planeCoordinates z) ∈ P.region ∩ {x | g x ∈ T l}} := fun l p =>
    (hcont p).isOpen_inter_preimage (P.region_fiber_open p) (twoLevelRanges_open c q l)
  refine ⟨3, fun l => {x | g x ∈ T l}, hfib, fun l => twoLevel_definable hdef c q l,
    ?_, ?_⟩
  · intro p z hz
    simp only [mem_ofPred_eq] at hz
    set y := g (Fin.append p (planeCoordinates z)) with hy
    by_cases hin : ∃ l, y ∈ T l
    · obtain ⟨l, hl⟩ := hin
      exact mem_iUnion.mpr ⟨l, subset_closure ⟨hz, hl⟩⟩
    push Not at hin
    have hyc : y = c ∨ y = q := by
      have h0 := hin 0
      have h1 := hin 1
      have h2 := hin 2
      simp only [hT, twoLevelRanges, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mem_Iio, mem_Ioo,
        mem_Ioi, not_lt, not_and_or] at h0 h1 h2
      rcases h1 with h1 | h1
      · left; linarith
      · right; linarith
    set r := (q - c) / 2 with hr
    have hr0 : 0 < r := by rw [hr]; linarith
    have hpunct : ∀ y', |y' - y| < r → y' ≠ y → ∃ l, y' ∈ T l := by
      intro y' hy' hne
      rw [abs_lt] at hy'
      rcases hyc with h | h
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨0, by simp only [hT, twoLevelRanges, Matrix.cons_val_zero, mem_Iio]; linarith⟩
        · exact ⟨1, by
            simp only [hT, twoLevelRanges, Matrix.cons_val_one, Matrix.cons_val_zero, mem_Ioo]
            constructor <;> linarith⟩
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨1, by
            simp only [hT, twoLevelRanges, Matrix.cons_val_one, Matrix.cons_val_zero, mem_Ioo]
            constructor <;> linarith⟩
        · exact ⟨2, by
            simp only [hT, twoLevelRanges, Matrix.cons_val_two, Matrix.tail_cons,
              Matrix.head_cons, mem_Ioi]
            linarith⟩
    have hO : IsOpen ({w : Plane | Fin.append p (planeCoordinates w) ∈ P.region} ∩
        (fun w : Plane => g (Fin.append p (planeCoordinates w))) ⁻¹' Metric.ball y r) :=
      (hcont p).isOpen_inter_preimage (P.region_fiber_open p) Metric.isOpen_ball
    have hcl : z ∈ closure (⋃ l, {w : Plane |
        Fin.append p (planeCoordinates w) ∈ P.region ∩ {x | g x ∈ T l}}) := by
      rw [mem_closure_iff]
      intro o ho hzo
      obtain ⟨w, hwo, hw, hne⟩ := hvar p z hz (o ∩ ({w : Plane |
        Fin.append p (planeCoordinates w) ∈ P.region} ∩
        (fun w : Plane => g (Fin.append p (planeCoordinates w))) ⁻¹' Metric.ball y r))
        ((ho.inter hO).mem_nhds ⟨hzo, hz, Metric.mem_ball_self hr0⟩)
      have hball : |g (Fin.append p (planeCoordinates w)) - y| < r := by
        have := hwo.2.2
        simpa [Real.dist_eq] using this
      obtain ⟨l, hl⟩ := hpunct _ hball hne
      exact ⟨w, hwo.1, mem_iUnion.mpr ⟨l, hw, hl⟩⟩
    rw [closure_iUnion_of_finite] at hcl
    exact hcl
  · intro l
    fin_cases l
    · exact h₁.mono fun V curve start finish _ h t ht => by
        simpa [hT, twoLevelRanges] using h t ht
    · exact h₂.mono fun V curve start finish _ h t ht => by
        simpa [hT, twoLevelRanges] using h t ht
    · exact h₃.mono fun V curve start finish _ h t ht => by
        simpa [hT, twoLevelRanges] using h t ht

end Hilbert16.PowerAnnuli
