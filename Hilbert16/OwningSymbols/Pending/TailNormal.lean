import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Normalization of tails

Source: 03-separation.tex:62–76,238–253; 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-! ## Elementary data -/

/-- The globally zero function, with one representative at every lift. -/
private def zeroFun (Tag : Type) (d : ℕ) : LiftedFunction Tag d where
  Representative := Tag
  tag := id
  domain := fun _ => Set.univ
  domain_open := fun _ => isOpen_univ
  value := fun _ _ => 0
  smooth := fun _ => contDiffOn_const
  overlap := fun _ _ _ _ _ => rfl

private theorem zeroFun_independent (node : Fin k → ℕ) (depth : ℕ) :
    (zeroFun Tag (n + k)).IndependentBefore node depth := by
  intro r x y _ _ _ _
  rfl

private theorem exceptional_nonnegative_local {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (i : Fin m) : 0 ≤ P.exceptional i := by
  cases h : P.uncappedAnchor i with
  | none => simp only [FreePath.exceptional, h]; norm_num
  | some x =>
    simp only [FreePath.exceptional, h]
    change 0 ≤ Real.log (2 + x)
    apply Real.log_nonneg
    have hx := P.uncapped_positive i x h
    linarith

private theorem enteringExceptional_nonnegative_local {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · exact exceptional_nonnegative_local P _
  · exact le_rfl

private theorem scale_re_positive_local {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j i : Fin m} {z : ℂ}
    (hji : j ≤ i) (hz : z ∈ (G.room sign j).domain) :
    0 < ((G.determination sign j).scale i z).re := by
  have href := G.reference_positive sign j i z.re hz.1
  have hpositive : 0 < P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact hpositive.trans_le (G.retained_buffer sign j i z hji hz)

private theorem complexIndependentJet_zero {d : ℕ} (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (fun _ : ComplexSpace d => (0 : ℂ)) = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons s rest ih =>
    funext x
    show fderiv ℝ (complexIndependentJet rest (fun _ : ComplexSpace d => (0 : ℂ))) x
        (Pi.single s.1 (if s.2 then Complex.I else 1)) = 0
    rw [ih]
    simp

private theorem logPlusNorm_zero : logPlusNorm 0 = 0 := by
  simp [logPlusNorm]

private theorem logPlusNorm_nonnegative (z : ℂ) : 0 ≤ logPlusNorm z := by
  rw [logPlusNorm]
  exact Real.log_nonneg (le_max_left _ _)

/-- Representatives of two equal lifted functions correspond, with the same
tag, domain and values. -/
private theorem representative_transport {d : ℕ} {g₁ g₂ : LiftedFunction Tag d} (h : g₁ = g₂)
    (r : g₂.Representative) :
    ∃ r' : g₁.Representative, g₁.tag r' = g₂.tag r ∧ g₁.domain r' = g₂.domain r ∧
      ∀ x, g₁.value r' x = g₂.value r x := by
  cases h
  exact ⟨r, rfl, rfl, fun _ => rfl⟩

/-- Evaluating a zero lifted function at one lift. -/
private def zeroFunEval {d : ℕ} (liftVal : Tag) {input : ℂ → ComplexSpace d} :
    LiftedEvaluation (zeroFun Tag d) Set.univ input where
  lift := liftVal
  jet := fun _ _ => 0
  locally_represented := by
    intro z _
    refine ⟨Set.univ, liftVal, isOpen_univ, Set.mem_univ z, rfl, ?_⟩
    intro w _
    refine ⟨Set.mem_univ w, fun word => ?_⟩
    show (0 : ℂ) = complexIndependentJet word ((zeroFun Tag d).value liftVal) (input w)
    rw [show (zeroFun Tag d).value liftVal = fun _ => 0 from rfl, complexIndependentJet_zero]

/-- The zero ordinary coefficient germ has the identically zero representative. -/
private def zeroOrdinaryCoefficient (n : ℕ) (b : Space n) :
    OrdinaryCoefficient n b (0 : ComplexOrdinaryGerm b) where
  domain := Set.univ
  domain_open := isOpen_univ
  contains_germ := Set.mem_univ _
  value := fun _ => 0
  analytic := analyticOnNhd_const
  coefficient_germ := rfl

private theorem ordinaryCoefficient_value_cast {N : ℕ} {b₀ : Space N}
    {c c' : ComplexOrdinaryGerm b₀} (h : c = c') (O : OrdinaryCoefficient N b₀ c) :
    ((h ▸ O) : OrdinaryCoefficient N b₀ c').value = O.value := by
  cases h
  rfl

/-- Functions on `Fin` agree at indices with equal values. -/
private theorem fin_apply_val {j : ℕ} {f : Fin j → ℝ} {a b : Fin j} (h : a.val = b.val) :
    f a = f b := by
  have : a = b := Fin.ext h
  rw [this]

/-! ## The prefix path of labels -/

private theorem onPrefixPath_root (p : Fin m) (π : Space p.val) :
    OnPrefixPath p π (PacketLabel.root m) := by
  intro l
  exact absurd l.isLt (Nat.not_lt_zero _)

private theorem onPrefixPath_leaf_iff {p : Fin m} {π : Space p.val} {ν : Space m} :
    OnPrefixPath p π (PacketLabel.leaf m ν) ↔
      ∀ (j : Fin m) (hj : j.val < p.val), ν j = π ⟨j.val, hj⟩ :=
  Iff.rfl

private theorem onPrefixPath_of_under {p : Fin m} {π : Space p.val} {α : PacketLabel m}
    (h : UnderPrefix p π α) : OnPrefixPath p π α := by
  obtain ⟨hle, hagree⟩ := h
  intro l hl
  have h1 : α.2 l = α.2 ⟨l.val, lt_of_lt_of_le hl hle⟩ :=
    fin_apply_val (f := α.2) (a := l) (b := ⟨l.val, lt_of_lt_of_le hl hle⟩) rfl
  exact h1.trans (hagree ⟨l.val, hl⟩)

private theorem child_snd_apply_lt {j : Fin m} {α : Space j.val} {a : ℝ}
    (l : Fin (PacketLabel.child j α a).1.val) (hl : l.val < j.val) :
    (PacketLabel.child j α a).2 l = α ⟨l.val, hl⟩ := by
  show (Fin.snoc α a : Fin (j.val + 1) → ℝ) l = α ⟨l.val, hl⟩
  simp only [Fin.snoc, dite_eq_left hl]
  exact congrArg α (Fin.ext rfl)

private theorem child_snd_apply_not_lt {j : Fin m} {α : Space j.val} {a : ℝ}
    (l : Fin (PacketLabel.child j α a).1.val) (hl : ¬ l.val < j.val) :
    (PacketLabel.child j α a).2 l = a := by
  show (Fin.snoc α a : Fin (j.val + 1) → ℝ) l = a
  simp only [Fin.snoc, dite_eq_right hl]
  exact cast_eq rfl a

private theorem onPrefixPath_child_iff {p : Fin m} {π : Space p.val} {j : Fin m}
    {α : Space j.val} {a : ℝ} :
    OnPrefixPath p π (PacketLabel.child j α a) ↔
      OnPrefixPath p π ⟨j.castSucc, α⟩ ∧ ∀ (h : j.val < p.val), a = π ⟨j.val, h⟩ := by
  constructor
  · intro h
    have hval : (PacketLabel.child j α a).1.val = j.val + 1 := rfl
    have hpar : (⟨j.castSucc, α⟩ : PacketLabel m).1.val = j.val := rfl
    refine ⟨fun l hl => ?_, fun hj => ?_⟩
    · have := h ⟨l.val, by omega⟩ hl
      rw [child_snd_apply_lt (α := α) (a := a) ⟨l.val, by omega⟩ (by simpa using l.isLt)] at this
      exact this
    · have := h ⟨j.val, by omega⟩ hj
      rw [child_snd_apply_not_lt (α := α) (a := a) ⟨j.val, by omega⟩ (by simp)] at this
      exact this
  · rintro ⟨h1, h2⟩ l hl
    have hval : (PacketLabel.child j α a).1.val = j.val + 1 := rfl
    by_cases hlj : l.val < j.val
    · rw [child_snd_apply_lt (α := α) (a := a) l hlj]
      exact h1 ⟨l.val, hlj⟩ hl
    · rw [child_snd_apply_not_lt (α := α) (a := a) l hlj]
      have hlj' : l.val = j.val := by omega
      have hlt : j.val < p.val := hlj' ▸ hl
      exact (h2 hlt).trans (fin_apply_val (f := π) (by rw [hlj']))

private theorem onPrefixPath_child_of_parent_ge {p : Fin m} {π : Space p.val} {j : Fin m}
    {α : Space j.val} (h : OnPrefixPath p π ⟨j.castSucc, α⟩) (hj : p.val ≤ j.val) {a : ℝ} :
    OnPrefixPath p π (PacketLabel.child j α a) := by
  refine (onPrefixPath_child_iff).mpr ⟨h, fun hl => ?_⟩
  exact absurd hl (by omega)

private theorem not_onPrefixPath_child_of_ne {p : Fin m} {π : Space p.val} {j : Fin m}
    {α : Space j.val} {a : ℝ} (hj : j.val < p.val) (ha : a ≠ π ⟨j.val, hj⟩) :
    ¬ OnPrefixPath p π (PacketLabel.child j α a) :=
  fun hc => ha ((onPrefixPath_child_iff.mp hc).2 hj)

private theorem not_onPrefixPath_child_of_not_parent {p : Fin m} {π : Space p.val} {j : Fin m}
    {α : Space j.val} {a : ℝ} (h : ¬ OnPrefixPath p π ⟨j.castSucc, α⟩) :
    ¬ OnPrefixPath p π (PacketLabel.child j α a) :=
  fun hc => h (onPrefixPath_child_iff.mp hc).1

/-! ## The normal tree -/

open Classical in
private def pathChildren (T : PacketTree m n b) (p : Fin m) (π : Space p.val)
    (sign : Bool) (j : Fin m) (α : Space j.val) : Set ℝ :=
  if OnPrefixPath p π ⟨j.castSucc, α⟩ then
    if h : j.val < p.val then {π ⟨j.val, h⟩} else T.children sign j α
  else ∅

private theorem pathChildren_off {T : PacketTree m n b} {p : Fin m} {π : Space p.val}
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (h : ¬ OnPrefixPath p π ⟨j.castSucc, α⟩) : pathChildren T p π sign j α = ∅ := by
  classical
  simp only [pathChildren]
  rw [if_neg h]

private theorem pathChildren_on_lt {T : PacketTree m n b} {p : Fin m} {π : Space p.val}
    {sign : Bool} {j : Fin m} {α : Space j.val} (h : OnPrefixPath p π ⟨j.castSucc, α⟩)
    (hj : j.val < p.val) : pathChildren T p π sign j α = {π ⟨j.val, hj⟩} := by
  classical
  simp only [pathChildren]
  rw [if_pos h, dite_eq_left hj]

private theorem pathChildren_on_ge {T : PacketTree m n b} {p : Fin m} {π : Space p.val}
    {sign : Bool} {j : Fin m} {α : Space j.val} (h : OnPrefixPath p π ⟨j.castSucc, α⟩)
    (hj : ¬ j.val < p.val) : pathChildren T p π sign j α = T.children sign j α := by
  classical
  simp only [pathChildren]
  rw [if_pos h, dite_eq_right hj]

private theorem pathChildren_left_finite (T : PacketTree m n b) (p : Fin m) (π : Space p.val)
    (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ) :
    (pathChildren T p π sign j α ∩ Set.Iic M).Finite := by
  by_cases hon : OnPrefixPath p π ⟨j.castSucc, α⟩
  · by_cases hj : j.val < p.val
    · rw [pathChildren_on_lt hon hj]
      exact (Set.finite_singleton _).subset Set.inter_subset_left
    · rw [pathChildren_on_ge hon hj]
      exact T.children_left_finite sign j α M
  · rw [pathChildren_off hon]
    exact (Set.finite_empty (α := ℝ)).subset Set.inter_subset_left

/-- A terminal leaf whose coefficient does not vanish has its prefix on the
path. -/
private theorem coeff_zero_of_leaf_off {V : PacketAtlas Tag F n b} {p : Fin m} {π : Space p.val}
    (hsupp : ∀ sign ν, (V.tree.array sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩)
    {sign : Bool} {ν : Space m} (h : ¬ OnPrefixPath p π (PacketLabel.leaf m ν)) :
    (V.tree.array sign).coeff (exponentOfCoordinates m ν) = 0 := by
  by_contra hc
  rw [onPrefixPath_leaf_iff] at h
  push_neg at h
  obtain ⟨j, hj, hne⟩ := h
  have := hsupp sign (exponentOfCoordinates m ν) hc j hj
  rw [exponentCoordinates_ofCoordinates] at this
  exact hne this

private theorem pathTree_absent_leaf (T : PacketTree m n b) (p : Fin m) (π : Space p.val)
    (hsupp : ∀ sign ν, (T.array sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩)
    (sign : Bool) (ν : Space m) (j : Fin m)
    (h : ν j ∉ pathChildren T p π sign j (PacketLabel.takePrefix ν j)) :
    (T.array sign).coeff (exponentOfCoordinates m ν) = 0 := by
  by_cases hon : OnPrefixPath p π ⟨j.castSucc, PacketLabel.takePrefix ν j⟩
  · by_cases hj : j.val < p.val
    · rw [pathChildren_on_lt hon hj] at h
      have hne : ν j ≠ π ⟨j.val, hj⟩ := by simpa using h
      by_contra hc
      have hc' := hsupp sign (exponentOfCoordinates m ν) hc j hj
      rw [exponentCoordinates_ofCoordinates] at hc'
      exact hne hc'
    · rw [pathChildren_on_ge hon hj] at h
      exact T.absent_leaf sign ν j h
  · rw [pathChildren_off hon] at h
    by_contra hc
    rw [OnPrefixPath] at hon
    push_neg at hon
    obtain ⟨l, hl, hne⟩ := hon
    have hc' := hsupp sign (exponentOfCoordinates m ν) hc ⟨l.val, lt_trans hl p.isLt⟩ hl
    rw [exponentCoordinates_ofCoordinates] at hc'
    refine hne ?_
    exact (fin_apply_val (f := ν) (a := ⟨l.val, lt_trans l.isLt j.isLt⟩)
      (b := ⟨l.val, lt_trans hl p.isLt⟩) rfl).trans hc'

private def pathTree (T : PacketTree m n b) (p : Fin m) (π : Space p.val)
    (hsupp : ∀ sign ν, (T.array sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩) :
    PacketTree m n b where
  children := pathChildren T p π
  children_left_finite := pathChildren_left_finite T p π
  array := T.array
  absent_leaf := pathTree_absent_leaf T p π hsupp

private theorem pathTree_array (T : PacketTree m n b) (p : Fin m) (π : Space p.val)
    (hsupp : ∀ sign ν, (T.array sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩) :
    (pathTree T p π hsupp).array = T.array := rfl

private theorem pathTree_children (T : PacketTree m n b) (p : Fin m) (π : Space p.val)
    (hsupp : ∀ sign ν, (T.array sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩)
    (sign : Bool) (j : Fin m) (α : Space j.val) :
    (pathTree T p π hsupp).children sign j α = pathChildren T p π sign j α := rfl

/-! ## The normal raw functions -/

open Classical in
private def pathRaw (V : PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val) :
    Bool → PacketLabel m → LiftedFunction Tag (n + k) :=
  fun sign α => if OnPrefixPath p π α then V.raw sign α else zeroFun Tag (n + k)

private theorem pathRaw_on {V : PacketAtlas Tag F n b} {p : Fin m} {π : Space p.val}
    {sign : Bool} {α : PacketLabel m} (h : OnPrefixPath p π α) :
    pathRaw V p π sign α = V.raw sign α := by
  classical
  simp only [pathRaw]
  rw [if_pos h]

private theorem pathRaw_off {V : PacketAtlas Tag F n b} {p : Fin m} {π : Space p.val}
    {sign : Bool} {α : PacketLabel m} (h : ¬ OnPrefixPath p π α) :
    pathRaw V p π sign α = zeroFun Tag (n + k) := by
  classical
  simp only [pathRaw]
  rw [if_neg h]

private theorem independentBefore_of_eq {g₁ g₂ : LiftedFunction Tag (n + k)}
    (h : g₁ = g₂) (node : Fin k → ℕ) (depth : ℕ) (hg : g₁.IndependentBefore node depth) :
    g₂.IndependentBefore node depth := by
  cases h
  exact hg

/-! ## The normal coefficients and atlas -/

open Classical in
private def pathCoefficient (V : PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val)
    (hsupp : ∀ sign ν, (V.tree.array sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩) :
    ∀ sign ν, OrdinaryCoefficient n b ((V.tree.array sign).coeff (exponentOfCoordinates m ν)) :=
  fun sign ν =>
    if h : OnPrefixPath p π (PacketLabel.leaf m ν) then V.coefficient sign ν
    else (coeff_zero_of_leaf_off hsupp h).symm ▸ zeroOrdinaryCoefficient n b

private theorem pathCoefficient_on {V : PacketAtlas Tag F n b} {p : Fin m}
    {π : Space p.val}
    {hsupp : ∀ sign ν, (V.tree.array sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩}
    {sign : Bool} {ν : Space m} (h : OnPrefixPath p π (PacketLabel.leaf m ν)) :
    pathCoefficient V p π hsupp sign ν = V.coefficient sign ν := by
  classical
  simp only [pathCoefficient]
  rw [dite_eq_left h]

private theorem pathCoefficient_value_on {V : PacketAtlas Tag F n b} {p : Fin m}
    {π : Space p.val}
    {hsupp : ∀ sign ν, (V.tree.array sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩}
    {sign : Bool} {ν : Space m} (h : OnPrefixPath p π (PacketLabel.leaf m ν)) :
    (pathCoefficient V p π hsupp sign ν).value = (V.coefficient sign ν).value := by
  classical
  simp only [pathCoefficient]
  rw [dite_eq_left h]

private theorem pathCoefficient_value_off {V : PacketAtlas Tag F n b} {p : Fin m}
    {π : Space p.val}
    {hsupp : ∀ sign ν, (V.tree.array sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩}
    {sign : Bool} {ν : Space m} (h : ¬ OnPrefixPath p π (PacketLabel.leaf m ν)) :
    (pathCoefficient V p π hsupp sign ν).value = fun _ => 0 := by
  classical
  simp only [pathCoefficient]
  rw [dite_eq_right h]
  exact (ordinaryCoefficient_value_cast _ (zeroOrdinaryCoefficient n b)).trans rfl

private def pathAtlas {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g) : PacketAtlas Tag F n b where
  tree := pathTree T.atlas.tree p π T.prefix_support
  raw := pathRaw T.atlas p π
  raw_independent := by
    intro sign α
    by_cases h : OnPrefixPath p π α
    · exact independentBefore_of_eq (g₁ := T.atlas.raw sign α)
        (g₂ := pathRaw T.atlas p π sign α) (pathRaw_on (V := T.atlas) (sign := sign) h).symm
        (fun l => (F.freeNode l).val) α.1.val (T.atlas.raw_independent sign α)
    · exact independentBefore_of_eq (g₁ := zeroFun Tag (n + k))
        (g₂ := pathRaw T.atlas p π sign α) (pathRaw_off (V := T.atlas) (sign := sign) h).symm
        (fun l => (F.freeNode l).val) α.1.val (zeroFun_independent _ _)
  central := T.atlas.central
  central_holomorphic := T.atlas.central_holomorphic
  root_coverage := by
    intro sign r x hx
    obtain ⟨r', htag, hdom, hval⟩ :=
      representative_transport (pathRaw_on (onPrefixPath_root p π)).symm r
    have hx' : x ∈ (T.atlas.raw sign (PacketLabel.root m)).domain r' := by rw [hdom]; exact hx
    obtain ⟨s⟩ := T.atlas.root_coverage sign r' x hx'
    exact ⟨{ representative := s.representative, contains := s.contains
             same_lift := by rw [s.same_lift, htag] }⟩
  root_identity := by
    intro sign lift x r s
    obtain ⟨r', htag, hdom, hval⟩ :=
      representative_transport (pathRaw_on (onPrefixPath_root p π)).symm r.representative
    have h := T.atlas.root_identity sign lift x
      ⟨r', by rw [hdom]; exact r.contains, by rw [htag]; exact r.same_lift⟩ s
    show (pathRaw T.atlas p π sign (PacketLabel.root m)).value r.representative x = _
    rw [← hval x]
    exact h
  coefficient := pathCoefficient T.atlas p π T.prefix_support
  terminal_identity := by
    intro sign ν r x hx hxc
    by_cases hleaf : OnPrefixPath p π (PacketLabel.leaf m ν)
    · obtain ⟨r', htag, hdom, hval⟩ :=
        representative_transport (pathRaw_on hleaf).symm r
      have hx' : x ∈ (T.atlas.raw sign (PacketLabel.leaf m ν)).domain r' := by rw [hdom]; exact hx
      have hcoef := pathCoefficient_on (V := T.atlas) (hsupp := T.prefix_support) (sign := sign) hleaf
      rw [hcoef] at hxc
      rw [show (pathRaw T.atlas p π sign (PacketLabel.leaf m ν)).value r x
            = (T.atlas.raw sign (PacketLabel.leaf m ν)).value r' x from (hval x).symm, hcoef]
      exact T.atlas.terminal_identity sign ν r' x hx' hxc
    · obtain ⟨r', htag, hdom, hval⟩ :=
        representative_transport (pathRaw_off hleaf).symm r
      rw [show (pathRaw T.atlas p π sign (PacketLabel.leaf m ν)).value r x = 0
            from (hval x).symm,
        pathCoefficient_value_off (V := T.atlas) (hsupp := T.prefix_support) hleaf]
  absent_raw := by
    intro sign j α a ha r x hx
    by_cases hon : OnPrefixPath p π ⟨j.castSucc, α⟩
    · by_cases hj : j.val < p.val
      · have h1 : (pathTree T.atlas.tree p π T.prefix_support).children sign j α
            = pathChildren T.atlas.tree p π sign j α :=
          pathTree_children T.atlas.tree p π T.prefix_support sign j α
        rw [h1, pathChildren_on_lt hon hj] at ha
        have hane : a ≠ π ⟨j.val, hj⟩ := by simpa using ha
        obtain ⟨r', htag, hdom, hval⟩ :=
          representative_transport (pathRaw_off (V := T.atlas)
            (not_onPrefixPath_child_of_ne hj hane)).symm r
        rw [show (pathRaw T.atlas p π sign (PacketLabel.child j α a)).value r x = 0
              from (hval x).symm]
      · have h1 : (pathTree T.atlas.tree p π T.prefix_support).children sign j α
            = pathChildren T.atlas.tree p π sign j α :=
          pathTree_children T.atlas.tree p π T.prefix_support sign j α
        rw [h1, pathChildren_on_ge hon hj] at ha
        obtain ⟨r', htag, hdom, hval⟩ :=
          representative_transport (pathRaw_on (V := T.atlas)
            (onPrefixPath_child_of_parent_ge hon (by omega))).symm r
        have hx' : x ∈ (T.atlas.raw sign (PacketLabel.child j α a)).domain r' := by
          rw [hdom]; exact hx
        rw [show (pathRaw T.atlas p π sign (PacketLabel.child j α a)).value r x
              = (T.atlas.raw sign (PacketLabel.child j α a)).value r' x from (hval x).symm]
        exact T.atlas.absent_raw sign j α a ha r' x hx'
    · have h1 : (pathTree T.atlas.tree p π T.prefix_support).children sign j α
          = pathChildren T.atlas.tree p π sign j α :=
        pathTree_children T.atlas.tree p π T.prefix_support sign j α
      rw [h1, pathChildren_off hon] at ha
      obtain ⟨r', htag, hdom, hval⟩ :=
        representative_transport (pathRaw_off (V := T.atlas)
          (not_onPrefixPath_child_of_not_parent hon)).symm r
      rw [show (pathRaw T.atlas p π sign (PacketLabel.child j α a)).value r x = 0
            from (hval x).symm]

private theorem pathAtlas_children {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
    (sign : Bool) (j : Fin m) (α : Space j.val) :
    (pathAtlas T).tree.children sign j α = pathChildren T.atlas.tree p π sign j α := rfl

private theorem pathAtlas_array {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g) :
    (pathAtlas T).tree.array = T.atlas.tree.array := rfl

private theorem pathAtlas_raw_on {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
    {sign : Bool} {α : PacketLabel m} (h : OnPrefixPath p π α) :
    (pathAtlas T).raw sign α = T.atlas.raw sign α :=
  pathRaw_on h

private theorem pathAtlas_raw_off {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
    {sign : Bool} {α : PacketLabel m} (h : ¬ OnPrefixPath p π α) :
    (pathAtlas T).raw sign α = zeroFun Tag (n + k) :=
  pathRaw_off h

private theorem pathAtlas_normal {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g) :
    NormalAtlas p π (pathAtlas T) := by
  constructor
  · intro sign j α a ha
    by_cases hon : OnPrefixPath p π ⟨j.castSucc, α⟩
    · by_cases hj : j.val < p.val
      · have hch : (pathAtlas T).tree.children sign j α = {π ⟨j.val, hj⟩} := by
          rw [pathAtlas_children]
          exact pathChildren_on_lt hon hj
        rw [hch] at ha
        have hae : a = π ⟨j.val, hj⟩ := by simpa using ha
        refine (onPrefixPath_child_iff).mpr ⟨hon, fun h => ?_⟩
        rw [hae]
      · have hch : (pathAtlas T).tree.children sign j α = T.atlas.tree.children sign j α := by
          rw [pathAtlas_children]
          exact pathChildren_on_ge hon hj
        exact onPrefixPath_child_of_parent_ge hon (by omega)
    · have hch : (pathAtlas T).tree.children sign j α = ∅ := by
        rw [pathAtlas_children]
        exact pathChildren_off hon
      rw [hch] at ha
      exact absurd ha (Set.notMem_empty a)
  · intro sign j hj α hon
    have hch : (pathAtlas T).tree.children sign j α = {π ⟨j.val, hj⟩} := by
      rw [pathAtlas_children]
      exact pathChildren_on_lt hon hj
    rw [hch]
    exact Set.mem_singleton _

/-! ## Evaluations of the normal atlas -/

/-- Transport a lifted evaluation to an equal function on an equal domain. -/
private def castEvalD {g₁ g₂ : LiftedFunction Tag (n + k)} {D₁ D₂ : Set ℂ}
    {input : ℂ → ComplexSpace (n + k)} (hg : g₂ = g₁) (hD : D₂ = D₁)
    (L : LiftedEvaluation g₁ D₁ input) : LiftedEvaluation g₂ D₂ input where
  lift := L.lift
  jet := L.jet
  locally_represented := by
    intro z hz
    rw [hD] at hz
    obtain ⟨W, r, hopen, hzW, htag, hjet⟩ := L.locally_represented z hz
    obtain ⟨r', htag', hdom', hval'⟩ := representative_transport hg r
    refine ⟨W, r', hopen, hzW, ?_, ?_⟩
    · rw [htag', htag]
    · intro w hw
      rw [hD] at hw
      refine ⟨by rw [hdom']; exact (hjet w hw).1, fun word => ?_⟩
      rw [show g₂.value r' = g₁.value r from funext hval']
      exact (hjet w hw).2 word

open Classical in
private def normalDomain {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R) {W : PacketRequest m n k b}
    {hW : (T.demand R hR).Refines W} {Tt : PacketTest F n b W} {E : PacketEvaluation C Tt}
    (sign : Bool) (α : PacketLabel m) : Set ℂ :=
  if OnPrefixPath p π α then (T.evaluate R hR W hW Tt E).domain sign α else Set.univ

private theorem normalDomain_on {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π g}
    {R : PacketRequest m n k b} {hR : PrefixTailRequest p π R} {W : PacketRequest m n k b}
    {hW : (T.demand R hR).Refines W} {Tt : PacketTest F n b W} {E : PacketEvaluation C Tt}
    {sign : Bool} {α : PacketLabel m} (h : OnPrefixPath p π α) :
    normalDomain T hR (W := W) (hW := hW) (Tt := Tt) (E := E) sign α
      = (T.evaluate R hR W hW Tt E).domain sign α := by
  classical
  simp only [normalDomain]
  rw [if_pos h]

private theorem normalDomain_off {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π g}
    {R : PacketRequest m n k b} {hR : PrefixTailRequest p π R} {W : PacketRequest m n k b}
    {hW : (T.demand R hR).Refines W} {Tt : PacketTest F n b W} {E : PacketEvaluation C Tt}
    {sign : Bool} {α : PacketLabel m} (h : ¬ OnPrefixPath p π α) :
    normalDomain T hR (W := W) (hW := hW) (Tt := Tt) (E := E) sign α = Set.univ := by
  classical
  simp only [normalDomain]
  rw [if_neg h]

private def normalRawEval {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R) {W : PacketRequest m n k b}
    {hW : (T.demand R hR).Refines W} {Tt : PacketTest F n b W} {E : PacketEvaluation C Tt}
    (sign : Bool) (α : PacketLabel m) :
    LiftedEvaluation ((pathAtlas T).raw sign α)
      (normalDomain T hR (W := W) (hW := hW) (Tt := Tt) (E := E) sign α) Tt.input := by
  classical
  by_cases h : OnPrefixPath p π α
  · exact castEvalD (g₁ := T.atlas.raw sign α) (pathAtlas_raw_on (T := T) h)
      (normalDomain_on (T := T) (R := R) (hR := hR) (W := W) (hW := hW) (Tt := Tt) (E := E) (sign := sign) h)
      ((T.evaluate R hR W hW Tt E).raw sign α)
  · exact castEvalD (g₁ := zeroFun Tag (n + k)) (pathAtlas_raw_off (T := T) h)
      (normalDomain_off (T := T) (R := R) (hR := hR) (W := W) (hW := hW) (Tt := Tt) (E := E) (sign := sign) h)
      (zeroFunEval (liftVal := if h2 : α.1.val < m then E.lift sign ⟨α.1.val, h2⟩ else E.terminalLift sign))

private theorem normalRawEval_jet_on {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π g}
    {R : PacketRequest m n k b} {hR : PrefixTailRequest p π R} {W : PacketRequest m n k b}
    {hW : (T.demand R hR).Refines W} {Tt : PacketTest F n b W} {E : PacketEvaluation C Tt}
    {sign : Bool} {α : PacketLabel m} (h : OnPrefixPath p π α) :
    (normalRawEval T hR (W := W) (hW := hW) (Tt := Tt) (E := E) sign α).jet
      = ((T.evaluate R hR W hW Tt E).raw sign α).jet := by
  classical
  unfold normalRawEval
  rw [dif_pos h]
  rfl

private theorem normalRawEval_jet_off {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π g}
    {R : PacketRequest m n k b} {hR : PrefixTailRequest p π R} {W : PacketRequest m n k b}
    {hW : (T.demand R hR).Refines W} {Tt : PacketTest F n b W} {E : PacketEvaluation C Tt}
    {sign : Bool} {α : PacketLabel m} (h : ¬ OnPrefixPath p π α) :
    (normalRawEval T hR (W := W) (hW := hW) (Tt := Tt) (E := E) sign α).jet = fun _ _ => 0 := by
  classical
  unfold normalRawEval
  rw [dif_neg h]
  rfl

private theorem normalRawEval_lift_on {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π g}
    {R : PacketRequest m n k b} {hR : PrefixTailRequest p π R} {W : PacketRequest m n k b}
    {hW : (T.demand R hR).Refines W} {Tt : PacketTest F n b W} {E : PacketEvaluation C Tt}
    {sign : Bool} {α : PacketLabel m} (h : OnPrefixPath p π α) :
    (normalRawEval T hR (W := W) (hW := hW) (Tt := Tt) (E := E) sign α).lift
      = ((T.evaluate R hR W hW Tt E).raw sign α).lift := by
  classical
  unfold normalRawEval
  rw [dif_pos h]
  rfl

private theorem normalRawEval_lift_off {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π g}
    {R : PacketRequest m n k b} {hR : PrefixTailRequest p π R} {W : PacketRequest m n k b}
    {hW : (T.demand R hR).Refines W} {Tt : PacketTest F n b W} {E : PacketEvaluation C Tt}
    {sign : Bool} {α : PacketLabel m} (h : ¬ OnPrefixPath p π α) :
    (normalRawEval T hR (W := W) (hW := hW) (Tt := Tt) (E := E) sign α).lift
      = (if h2 : α.1.val < m then E.lift sign ⟨α.1.val, h2⟩ else E.terminalLift sign) := by
  classical
  unfold normalRawEval
  rw [dif_neg h]
  rfl

/-- Normalizing the domain retains the original comparisons and the required occurrences.
See 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–77,95–109,356–402. -/
private def normalEval {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (W : PacketRequest m n k b)
    (hW : (T.demand R hR).Refines W) (Tt : PacketTest F n b W)
    (E : PacketEvaluation C Tt) : TailEvalOn (tailRequested p π R) (pathAtlas T) E where
  room := (T.evaluate R hR W hW Tt E).room
  coverageThreshold := (T.evaluate R hR W hW Tt E).coverageThreshold
  coverage_ready := (T.evaluate R hR W hW Tt E).coverage_ready
  domain := normalDomain T hR (W := W) (hW := hW) (Tt := Tt) (E := E)
  domain_open := fun sign α => by
    classical
    simp only [normalDomain]
    split_ifs
    · exact (T.evaluate R hR W hW Tt E).domain_open sign α
    · exact isOpen_univ
  terminal_lift := by
    intro sign ν
    by_cases h : OnPrefixPath p π (PacketLabel.leaf m ν)
    · rw [normalRawEval_lift_on h, (T.evaluate R hR W hW Tt E).terminal_lift sign ν]
    · rw [normalRawEval_lift_off h,
        dif_neg (show ¬ (PacketLabel.leaf m ν).1.val < m from Nat.lt_irrefl _)]
  raw := normalRawEval T hR (W := W) (hW := hW) (Tt := Tt) (E := E)
  lift := by
    intro sign j α
    by_cases h : OnPrefixPath p π ⟨j.castSucc, α⟩
    · rw [normalRawEval_lift_on h, (T.evaluate R hR W hW Tt E).lift sign j α]
    · rw [normalRawEval_lift_off h,
        dif_pos (show (⟨j.castSucc, α⟩ : PacketLabel m).1.val < m from j.isLt)]
      exact congrArg (E.lift sign) (Fin.ext rfl)
  requested := by
    intro sign j α hα
    by_cases h : OnPrefixPath p π ⟨j.castSucc, α⟩
    · rw [normalDomain_on h]
      exact (T.evaluate R hR W hW Tt E).requested sign j α hα
    · rw [normalDomain_off h]
      exact Set.subset_univ _
  domain_uses := by
    intro u hu hb
    by_cases h : OnPrefixPath p π u.label
    · rw [normalDomain_on h]
      exact (T.evaluate R hR W hW Tt E).domain_uses u hu hb
    · rw [normalDomain_off h]
      intro _
      exact Set.subset_univ _

private theorem normalEval_domain {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π g}
    {R : PacketRequest m n k b} {hR : PrefixTailRequest p π R} {W : PacketRequest m n k b}
    {hW : (T.demand R hR).Refines W} {Tt : PacketTest F n b W} {E : PacketEvaluation C Tt}
    (sign : Bool) (α : PacketLabel m) :
    (normalEval T R hR W hW Tt E).domain sign α
      = normalDomain T hR (W := W) (hW := hW) (Tt := Tt) (E := E) sign α := rfl

private theorem normalEval_raw {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π g}
    {R : PacketRequest m n k b} {hR : PrefixTailRequest p π R} {W : PacketRequest m n k b}
    {hW : (T.demand R hR).Refines W} {Tt : PacketTest F n b W} {E : PacketEvaluation C Tt}
    (sign : Bool) (α : PacketLabel m) :
    (normalEval T R hR W hW Tt E).raw sign α
      = normalRawEval T hR (W := W) (hW := hW) (Tt := Tt) (E := E) sign α := rfl

private theorem normalEval_jet_on {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π g}
    {R : PacketRequest m n k b} {hR : PrefixTailRequest p π R} {W : PacketRequest m n k b}
    {hW : (T.demand R hR).Refines W} {Tt : PacketTest F n b W} {E : PacketEvaluation C Tt}
    {sign : Bool} {α : PacketLabel m} (h : OnPrefixPath p π α) :
    ((normalEval T R hR W hW Tt E).raw sign α).jet
      = ((T.evaluate R hR W hW Tt E).raw sign α).jet := by
  rw [normalEval_raw]
  exact normalRawEval_jet_on h

private theorem normalEval_jet_off {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π g}
    {R : PacketRequest m n k b} {hR : PrefixTailRequest p π R} {W : PacketRequest m n k b}
    {hW : (T.demand R hR).Refines W} {Tt : PacketTest F n b W} {E : PacketEvaluation C Tt}
    {sign : Bool} {α : PacketLabel m} (h : ¬ OnPrefixPath p π α) :
    ((normalEval T R hR W hW Tt E).raw sign α).jet = fun _ _ => 0 := by
  rw [normalEval_raw]
  exact normalRawEval_jet_off h

/-! ## Defects, sources and bounds on the normal atlas -/

private theorem liftedDefect_congr {g₁ g₂ : LiftedFunction Tag (n + k)} {D₁ D₂ : Set ℂ}
    {input : ℂ → ComplexSpace (n + k)} {L₁ : LiftedEvaluation g₁ D₁ input}
    {L₂ : LiftedEvaluation g₂ D₂ input} (hjet : ∀ w z, L₁.jet w z = L₂.jet w z)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k)) (z : ℂ) :
    liftedDefect L₁ word direction z = liftedDefect L₂ word direction z := by
  have h : L₁.jet = L₂.jet := funext fun w => funext fun z => hjet w z
  cases direction with
  | independent j => simp only [liftedDefect, h]
  | path => simp only [liftedDefect, h]

private theorem liftedDefect_zeroJet {g : LiftedFunction Tag (n + k)} {D : Set ℂ}
    {input : ℂ → ComplexSpace (n + k)} (L : LiftedEvaluation g D input)
    (hjet : L.jet = fun _ _ => 0) (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (z : ℂ) : liftedDefect L word direction z = 0 := by
  have h : L.jet word = fun _ => 0 := by rw [hjet]
  cases direction with
  | independent j => simp only [liftedDefect, hjet, Pi.zero_apply]; simp
  | path => simp only [liftedDefect, h, Pi.zero_apply]; simp [fderiv_const]

private def normalSourcesOn {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R) {W : PacketRequest m n k b}
    (hW : (T.demand R hR).Refines W) {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (TB : TailBoundsOn (tailRequested p π R) T.atlas A E B
      (fun a => T.evaluate R hR W hW (A.test a) (E a)))
    {i : ι} {sign : Bool} {j : Fin m} {α : Space j.val}
    (hα : (tailRequested p π R).RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ (tailRequested p π R).derivatives) (direction : DefectDirection (n + k))
    (hp : OnPrefixPath p π ⟨j.castSucc, α⟩) :
    TailSourcesOn (normalEval T R hR W hW (A.test i) (E i)) sign j α word direction
      TB.threshold where
  count := (TB.sources i sign j α hα word hw direction).count
  cutoff := (TB.sources i sign j α hα word hw direction).cutoff
  source := (TB.sources i sign j α hα word hw direction).source
  domain := by
    rw [normalEval_domain, normalDomain_on hp]
    exact (TB.sources i sign j α hα word hw direction).domain
  exact_sum := by
    intro z hz
    have hcongr := liftedDefect_congr
      (L₁ := (normalEval T R hR W hW (A.test i) (E i)).raw sign ⟨j.castSucc, α⟩)
      (L₂ := (T.evaluate R hR W hW (A.test i) (E i)).raw sign ⟨j.castSucc, α⟩)
      (fun w x => by rw [normalEval_jet_on hp]) word direction z
    rw [hcongr]
    exact (TB.sources i sign j α hα word hw direction).exact_sum z hz
  root_count := (TB.sources i sign j α hα word hw direction).root_count

private def normalSourcesOff {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R) {W : PacketRequest m n k b}
    (hW : (T.demand R hR).Refines W) {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (TB : TailBoundsOn (tailRequested p π R) T.atlas A E B
      (fun a => T.evaluate R hR W hW (A.test a) (E a)))
    {i : ι} {sign : Bool} {j : Fin m} {α : Space j.val}
    (hα : (tailRequested p π R).RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ (tailRequested p π R).derivatives) (direction : DefectDirection (n + k))
    (hp : ¬ OnPrefixPath p π ⟨j.castSucc, α⟩) :
    TailSourcesOn (normalEval T R hR W hW (A.test i) (E i)) sign j α word direction
      TB.threshold where
  count := 0
  cutoff := Fin.elim0
  source := fun q => q.elim0
  domain := by
    rw [normalEval_domain, normalDomain_off hp]
    exact Set.subset_univ _
  exact_sum := by
    intro z hz
    have hjet : ((normalEval T R hR W hW (A.test i) (E i)).raw sign ⟨j.castSucc, α⟩).jet
        = fun _ _ => 0 := normalEval_jet_off hp
    rw [liftedDefect_zeroJet _ hjet word direction z]
    simp
  root_count := fun _ => rfl

open Classical in
private def normalSources {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R) {W : PacketRequest m n k b}
    (hW : (T.demand R hR).Refines W) {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (TB : TailBoundsOn (tailRequested p π R) T.atlas A E B
      (fun a => T.evaluate R hR W hW (A.test a) (E a)))
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : (tailRequested p π R).RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ (tailRequested p π R).derivatives) (direction : DefectDirection (n + k)) :
    TailSourcesOn (normalEval T R hR W hW (A.test i) (E i)) sign j α word direction
      TB.threshold :=
  if hp : OnPrefixPath p π ⟨j.castSucc, α⟩ then
    normalSourcesOn (T := T) (hR := hR) (hW := hW) (A := A) (E := E) (B := B) (TB := TB)
      (i := i) (sign := sign) (j := j) (α := α) (hα := hα) (word := word) (hw := hw)
      (direction := direction) (hp := hp)
  else
    normalSourcesOff (T := T) (hR := hR) (hW := hW) (A := A) (E := E) (B := B) (TB := TB)
      (i := i) (sign := sign) (j := j) (α := α) (hα := hα) (word := word) (hw := hw)
      (direction := direction) (hp := hp)

private theorem normalSources_on {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π g}
    {R : PacketRequest m n k b} {hR : PrefixTailRequest p π R} {W : PacketRequest m n k b}
    {hW : (T.demand R hR).Refines W} {ι : Type} {A : ControlledPacketTests F b W ι}
    {E : ∀ a, PacketEvaluation C (A.test a)} {B : DifferentiatedPacketBounds A E}
    {TB : TailBoundsOn (tailRequested p π R) T.atlas A E B
      (fun a => T.evaluate R hR W hW (A.test a) (E a))}
    {i : ι} {sign : Bool} {j : Fin m} {α : Space j.val}
    (hα : (tailRequested p π R).RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ (tailRequested p π R).derivatives) (direction : DefectDirection (n + k))
    (hp : OnPrefixPath p π ⟨j.castSucc, α⟩) :
    normalSources T hR hW A E B TB i sign j α hα word hw direction
      = normalSourcesOn (T := T) (hR := hR) (hW := hW) (A := A) (E := E) (B := B) (TB := TB)
        (i := i) (sign := sign) (j := j) (α := α) (hα := hα) (word := word) (hw := hw)
        (direction := direction) (hp := hp) := by
  unfold normalSources
  rw [dif_pos hp]

private theorem normalSources_off {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore C D p π g}
    {R : PacketRequest m n k b} {hR : PrefixTailRequest p π R} {W : PacketRequest m n k b}
    {hW : (T.demand R hR).Refines W} {ι : Type} {A : ControlledPacketTests F b W ι}
    {E : ∀ a, PacketEvaluation C (A.test a)} {B : DifferentiatedPacketBounds A E}
    {TB : TailBoundsOn (tailRequested p π R) T.atlas A E B
      (fun a => T.evaluate R hR W hW (A.test a) (E a))}
    {i : ι} {sign : Bool} {j : Fin m} {α : Space j.val}
    (hα : (tailRequested p π R).RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ (tailRequested p π R).derivatives) (direction : DefectDirection (n + k))
    (hp : ¬ OnPrefixPath p π ⟨j.castSucc, α⟩) :
    normalSources T hR hW A E B TB i sign j α hα word hw direction
      = normalSourcesOff (T := T) (hR := hR) (hW := hW) (A := A) (E := E) (B := B) (TB := TB)
        (i := i) (sign := sign) (j := j) (α := α) (hα := hα) (word := word) (hw := hw)
        (direction := direction) (hp := hp) := by
  unfold normalSources
  rw [dif_neg hp]


private theorem onPrefixPath_self {p : Fin m} {π : Space p.val} :
    OnPrefixPath p π ⟨p.castSucc, π⟩ := by
  intro l _
  exact fin_apply_val (f := π) rfl

private theorem localPacketFormula_of_eq {C : PacketCore Tag F n b}
    {g₁ g₂ : LiftedFunction Tag (n + k)} {f : PacketFormula C}
    (h : g₁ = g₂) (hf : LocalPacketFormula C g₂ f) : LocalPacketFormula C g₁ f := by
  cases h
  exact hf

private theorem zeroLocalPacketFormula {C : PacketCore Tag F n b} :
    LocalPacketFormula C (zeroFun Tag (n + k)) (PacketFormula.constant (0 : ℂ)) where
  local_formula := by
    intro r x _
    refine ⟨Set.univ, fun _ _ => 0, isOpen_univ, Set.mem_univ x, Set.subset_univ _, ?_, ?_, ?_⟩
    · intro a ha
      simp [PacketFormula.atoms] at ha
    · intro y _
      trivial
    · intro y _
      rfl

private theorem onPrefixPath_transition {p : Fin m} {π : Space p.val} {R : PacketRequest m n k b}
    (hR : PrefixTailRequest p π R) {t : TransitionRequest m} (ht : t ∈ R.transitions) :
    OnPrefixPath p π ⟨t.band.castSucc, t.prefixValues⟩ := by
  intro l hl
  exact (hR.2 t ht).2 l hl

private def normalTransition {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R) {W : PacketRequest m n k b}
    (hW : (T.demand R hR).Refines W) {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) {t : TransitionRequest m}
    (ht : t ∈ (tailRequested p π R).transitions) {H : RateThreshold m} {Kd : ℝ}
    (OT : TailTransitionOn (tailRequested p π R) T.atlas A E
      (fun a => T.evaluate R hR W hW (A.test a) (E a)) t H Kd) :
    TailTransitionOn (tailRequested p π R) (pathAtlas T) A E
      (fun a => normalEval T R hR W hW (A.test a) (E a)) t H Kd where
  truncation :=
    { cutoff := OT.truncation.cutoff
      deeper := OT.truncation.deeper
      terms := OT.truncation.terms
      exact_terms := by
        intro a
        rw [pathAtlas_children (T := T),
          pathChildren_on_ge (onPrefixPath_transition hR ht) (by have := hR.2 t ht; omega)]
        exact OT.truncation.exact_terms a }
  truncation_terms := OT.truncation_terms
  remainder := OT.remainder
  local_remainder := by
    intro i z hz
    obtain ⟨W', parent, child, rate, hopen, hmem, hdomP, htagP, hchild, hlog, hlogtag, hrem⟩ :=
      OT.local_remainder i z hz
    have hon : OnPrefixPath p π ⟨t.band.castSucc, t.prefixValues⟩ :=
      onPrefixPath_transition (R := R) hR ht
    obtain ⟨parent', htagP', hdomP', hvalP'⟩ := representative_transport
      (pathAtlas_raw_on (T := T) hon) parent
    have hchildOn : ∀ a : OT.truncation.terms,
        OnPrefixPath p π (PacketLabel.child t.band t.prefixValues a.val) :=
      fun a => onPrefixPath_child_of_parent_ge hon (by have := hR.2 t ht; omega)
    choose child' htagC' hdomC' hvalC' using fun a =>
      representative_transport (pathAtlas_raw_on (T := T) (hchildOn a)) (child a)
    refine ⟨W', parent', child', rate, hopen, hmem, ?_, ?_, ?_, hlog, hlogtag, ?_⟩
    · rw [hdomP']; exact hdomP
    · rw [htagP']; exact htagP
    · intro a
      exact ⟨by rw [hdomC' a]; exact (hchild a).1, by
        rw [htagC' a]
        exact (hchild a).2.trans (normalRawEval_lift_on (T := T) (hchildOn a)).symm⟩
    · intro word
      have hfun : (fun x =>
          ((pathAtlas T).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value parent' x -
            ∑ a : OT.truncation.terms,
              Complex.exp (-(a.val : ℂ) *
                Complex.exp ((C.logarithm t.sign t.band t.band).value rate x)) *
                ((pathAtlas T).raw t.sign
                  (PacketLabel.child t.band t.prefixValues a.val)).value (child' a) x) =
          (fun x =>
          (T.atlas.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value parent x -
            ∑ a : OT.truncation.terms,
              Complex.exp (-(a.val : ℂ) *
                Complex.exp ((C.logarithm t.sign t.band t.band).value rate x)) *
                (T.atlas.raw t.sign
                  (PacketLabel.child t.band t.prefixValues a.val)).value (child a) x) := by
        funext x
        rw [hvalP' x]
        congr 1
        exact Finset.sum_congr rfl (fun a _ => by rw [hvalC' a x])
      rw [hfun]
      exact hrem word
  estimate := OT.estimate

private def normalBounds {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R) {W : PacketRequest m n k b}
    (hW : (T.demand R hR).Refines W) {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (TB : TailBoundsOn (tailRequested p π R) T.atlas A E B
      (fun a => T.evaluate R hR W hW (A.test a) (E a))) :
    TailBoundsOn (tailRequested p π R) (pathAtlas T) A E B
      (fun a => normalEval T R hR W hW (A.test a) (E a)) where
  constant := TB.constant
  constant_positive := TB.constant_positive
  threshold := TB.threshold
  threshold_expressions := TB.threshold_expressions
  threshold_base := TB.threshold_base
  cap_control := TB.cap_control
  coverage := by
    intro i sign α z hw hd
    rw [normalEval_domain]
    by_cases hp : OnPrefixPath p π α
    · rw [normalDomain_on hp]
      exact TB.coverage i sign α z hw hd
    · rw [normalDomain_off hp]
      exact Set.mem_univ _
  growth := by
    intro i sign j α word hw z hz
    by_cases hp : OnPrefixPath p π ⟨j.castSucc, α⟩
    · rw [normalEval_jet_on hp]
      exact TB.growth i sign j α word hw z hz
    · rw [normalEval_jet_off hp]
      show logPlusNorm 0 ≤ _
      rw [logPlusNorm_zero]
      exact add_nonneg
        (mul_nonneg TB.constant_positive.le
          (scale_re_positive_local ((A.test i).onTail (tailRequested p π R)
              (normalEval T R hR W hW (A.test i) (E i)).room).geometry le_rfl hz.1.1.1).le)
        (mul_nonneg TB.constant_positive.le (enteringExceptional_nonnegative_local (A.test i).path j))
  side_growth := by
    intro i sign j α word hw z hz hr
    by_cases hp : OnPrefixPath p π ⟨j.castSucc, α⟩
    · rw [normalEval_jet_on hp]
      exact TB.side_growth i sign j α word hw z hz hr
    · rw [normalEval_jet_off hp]
      show logPlusNorm 0 ≤ _
      rw [logPlusNorm_zero]
      exact mul_nonneg TB.constant_positive.le
        (scale_re_positive_local ((A.test i).onTail (tailRequested p π R)
              (normalEval T R hR W hW (A.test i) (E i)).room).geometry le_rfl hz.1.1).le
  safe_columns := by
    intro i u col sign j α word hw z hz hr
    by_cases hp : OnPrefixPath p π ⟨j.castSucc, α⟩
    · rw [normalEval_jet_on hp]
      exact TB.safe_columns i u col sign j α word hw z hz hr
    · rw [normalEval_jet_off hp]
      show logPlusNorm 0 ≤ _
      rw [logPlusNorm_zero]
      exact mul_nonneg TB.constant_positive.le
        (scale_re_positive_local ((A.test i).onTail (tailRequested p π R)
              (normalEval T R hR W hW (A.test i) (E i)).room).geometry le_rfl hz.1.1.1).le
  sourceCount := TB.sourceCount
  sourcePrecision := TB.sourcePrecision
  sourcePrecision_positive := TB.sourcePrecision_positive
  sources := fun i sign j α hα word hw direction =>
    normalSources T hR hW A E B TB i sign j α hα word hw direction
  source_count := by
    intro i sign j α ha word hw direction
    by_cases hp : OnPrefixPath p π ⟨j.castSucc, α⟩
    · rw [normalSources_on (T := T) (TB := TB) (hα := ha) (word := word) (hw := hw)
        (direction := direction) hp]
      exact TB.source_count i sign j α ha word hw direction
    · rw [normalSources_off (T := T) (TB := TB) (hα := ha) (word := word) (hw := hw)
        (direction := direction) hp]
      exact Nat.zero_le _
  source_precision := by
    intro i sign j α ha word hw direction
    by_cases hp : OnPrefixPath p π ⟨j.castSucc, α⟩
    · rw [normalSources_on (T := T) (TB := TB) (hα := ha) (word := word) (hw := hw)
        (direction := direction) hp]
      intro q
      exact TB.source_precision i sign j α ha word hw direction q
    · have hc : (normalSources T hR hW A E B TB i sign j α ha word hw direction).count = 0 := by
        rw [normalSources_off (T := T) (TB := TB) (hα := ha) (word := word) (hw := hw)
          (direction := direction) hp]
        rfl
      intro q
      exact absurd (by rw [← hc]; exact q.isLt) (Nat.not_lt_zero _)
  source_prefactor := by
    intro i sign j α ha word hw direction
    by_cases hp : OnPrefixPath p π ⟨j.castSucc, α⟩
    · rw [normalSources_on (T := T) (TB := TB) (hα := ha) (word := word) (hw := hw)
        (direction := direction) hp]
      intro q
      exact TB.source_prefactor i sign j α ha word hw direction q
    · have hc : (normalSources T hR hW A E B TB i sign j α ha word hw direction).count = 0 := by
        rw [normalSources_off (T := T) (TB := TB) (hα := ha) (word := word) (hw := hw)
          (direction := direction) hp]
        rfl
      intro q
      exact absurd (by rw [← hc]; exact q.isLt) (Nat.not_lt_zero _)
  source_cost := by
    intro i sign j α ha word hw direction
    by_cases hp : OnPrefixPath p π ⟨j.castSucc, α⟩
    · rw [normalSources_on (T := T) (TB := TB) (hα := ha) (word := word) (hw := hw)
        (direction := direction) hp]
      intro q
      exact TB.source_cost i sign j α ha word hw direction q
    · have hc : (normalSources T hR hW A E B TB i sign j α ha word hw direction).count = 0 := by
        rw [normalSources_off (T := T) (TB := TB) (hα := ha) (word := word) (hw := hw)
          (direction := direction) hp]
        rfl
      intro q
      exact absurd (by rw [← hc]; exact q.isLt) (Nat.not_lt_zero _)
  lossFactor := TB.lossFactor
  lossFactor_nonnegative := TB.lossFactor_nonnegative
  lossOffset := TB.lossOffset
  lossOffset_nonnegative := TB.lossOffset_nonnegative
  losses := by
    intro eta c hEta hc i sign j z U hz hLC hsc sign' α hα word hw hzdl
    by_cases hp : OnPrefixPath p π α
    · rw [normalEval_jet_on hp]
      apply TB.losses eta c hEta hc i sign j z U hz hLC hsc sign' α hα word hw
      unfold TailEvalOn.lossDomain at hzdl ⊢
      rw [normalEval_domain, normalDomain_on hp] at hzdl
      exact hzdl
    · rw [normalEval_jet_off hp]
      show logPlusNorm 0 ≤ _
      rw [logPlusNorm_zero]
      have hbase : 0 ≤ eta * U + c :=
        (add_nonneg (abs_nonneg _) (logPlusNorm_nonnegative _)).trans
          (hsc sign j j le_rfl hz)
      exact add_nonneg (mul_nonneg TB.lossFactor_nonnegative hbase) TB.lossOffset_nonnegative
  join_losses := by
    intro eta c hEta hc i j z hJC sign l α hjl hα word hw hz hzd
    by_cases hp : OnPrefixPath p π ⟨l.castSucc, α⟩
    · rw [normalEval_domain, normalDomain_on hp] at hzd
      rw [normalEval_jet_on hp]
      exact TB.join_losses eta c hEta hc i j z hJC sign l α hjl hα word hw hz hzd
    · rw [normalEval_jet_off hp]
      show logPlusNorm 0 ≤ _
      rw [logPlusNorm_zero]
      have hbase : 0 ≤ eta * (A.test i).path.joinCost j z.re + c :=
        (add_nonneg (abs_nonneg _) (logPlusNorm_nonnegative _)).trans
          (hJC.2.2.2 sign l l hjl le_rfl hz)
      exact add_nonneg (mul_nonneg TB.lossFactor_nonnegative hbase) TB.lossOffset_nonnegative
  transitionThreshold := TB.transitionThreshold
  transitionThreshold_expressions := TB.transitionThreshold_expressions
  transitionConstant := TB.transitionConstant
  transition := fun t ht =>
    normalTransition T hR hW A E ht (TB.transition t ht)

/-- Forgetting demands of the test does not change the domains of the normalized tail's
evaluation. Source: 04-calculus.tex:93–109,101–127,245–268. -/
theorem normalEval_weaken {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (W W' : PacketRequest m n k b)
    (hW : (T.demand R hR).Refines W) (hW' : (T.demand R hR).Refines W') (h : W.Refines W') (hB : W.backstep = W'.backstep)
    (Tt : PacketTest F n b W') (E : PacketEvaluation C Tt) :
    (normalEval T R hR W hW (Tt.weaken h) (E.weaken h)).domain =
      (normalEval T R hR W' hW' Tt E).domain := by
  classical
  funext sign α
  change normalDomain T hR (W := W) (hW := hW) (Tt := Tt.weaken h) (E := E.weaken h) sign α =
    normalDomain T hR (W := W') (hW := hW') (Tt := Tt) (E := E) sign α
  unfold normalDomain
  by_cases hp : OnPrefixPath p π α
  · simp only [if_pos hp]
    exact congrFun (congrFun (T.evaluate_weaken R hR W W' hW hW' h hB Tt E) sign) α
  · simp only [if_neg hp]

private def normalTail {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g) :
    PacketTailCore C D p π g where
  atlas := pathAtlas T
  root_eq := fun sign => by
    rw [pathAtlas_raw_on (T := T) onPrefixPath_self]
    exact T.root_eq sign
  prefix_support := fun sign ν h => T.prefix_support sign ν h
  formula := fun sign α hm => by
    by_cases h : OnPrefixPath p π α
    · obtain ⟨f, hf⟩ := T.formula sign α hm
      exact ⟨f, localPacketFormula_of_eq (pathAtlas_raw_on (T := T) h) hf⟩
    · exact ⟨PacketFormula.constant 0,
        localPacketFormula_of_eq (pathAtlas_raw_off (T := T) h) zeroLocalPacketFormula⟩
  demand := T.demand
  demand_refines := T.demand_refines
  demand_guarded := T.demand_guarded
  demand_loose := T.demand_loose
  demand_raiseSideWeight := T.demand_raiseSideWeight
  demand_transitions := T.demand_transitions
  demand_growthExtension := T.demand_growthExtension
  demand_mono := T.demand_mono
  demand_itemFits := T.demand_itemFits
  demand_floor := T.demand_floor
  evaluate := fun R hR W hW Tt E => normalEval T R hR W hW Tt E
  evaluate_weaken := fun R hR W W' hW hW' h hB Tt E => normalEval_weaken T R hR W W' hW hW' h hB Tt E
  demand_sameShape := T.demand_sameShape
  growth_sameShape := fun L L' h K => by simp only [T.growth_sameShape L L' h K]
  growth := fun L K => max (T.growth L K) 1
  growth_raiseSideWeight := fun L W K => by rw [T.growth_raiseSideWeight]
  growthOfBase := fun R hR W hW ι A E L hL K hLR hK => by
    obtain ⟨H, hH, hg, hsg⟩ := T.growthOfBase R hR W hW ι A E L hL K hLR hK
    refine ⟨H, hH, ?_, ?_⟩
    · intro i sign j α word hw z hz
      by_cases hp : OnPrefixPath p π ⟨j.castSucc, α⟩
      · rw [normalEval_jet_on hp]
        refine (hg i sign j α word hw z hz).trans (add_le_add ?_ ?_)
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _)
            (scale_re_positive_local ((A.test i).onTail (tailRequested p π R)
              (normalEval T R hR W hW (A.test i) (E i)).room).geometry le_rfl hz.1.1.1).le
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _)
            (enteringExceptional_nonnegative_local (A.test i).path j)
      · rw [normalEval_jet_off hp]
        show logPlusNorm 0 ≤ _
        rw [logPlusNorm_zero]
        exact add_nonneg
          (mul_nonneg (le_trans zero_le_one (le_max_right _ _))
            (scale_re_positive_local ((A.test i).onTail (tailRequested p π R)
              (normalEval T R hR W hW (A.test i) (E i)).room).geometry le_rfl hz.1.1.1).le)
          (mul_nonneg (le_trans zero_le_one (le_max_right _ _))
            (enteringExceptional_nonnegative_local (A.test i).path j))
    · intro i sign j α word hw z hz hr
      by_cases hp : OnPrefixPath p π ⟨j.castSucc, α⟩
      · rw [normalEval_jet_on hp]
        exact (hsg i sign j α word hw z hz hr).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (scale_re_positive_local ((A.test i).onTail (tailRequested p π R)
              (normalEval T R hR W hW (A.test i) (E i)).room).geometry le_rfl hz.1.1).le)
      · rw [normalEval_jet_off hp]
        show logPlusNorm 0 ≤ _
        rw [logPlusNorm_zero]
        exact mul_nonneg (le_trans zero_le_one (le_max_right _ _))
          (scale_re_positive_local ((A.test i).onTail (tailRequested p π R)
              (normalEval T R hR W hW (A.test i) (E i)).room).geometry le_rfl hz.1.1).le
  sideNeed := T.sideNeed
  sideNeed_raiseSideWeight := T.sideNeed_raiseSideWeight
  bounds := fun R hR hG W hW ι A E B K hK hside =>
    ⟨normalBounds T hR hW A E B
      (Classical.choice (T.bounds R hR hG W hW ι A E B K hK hside))⟩

/-- The literal normalized tail, retaining its original construction.
Source: 03-separation.tex:62–76,238–253; 04-calculus.tex:245–268. -/
def normalTailCoreOf {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g) :
    PacketTailCore C D p π g := normalTail T

/-- A common jet bound is preserved by normalization, as the off-path
functions become zero. Source: 04-calculus.tex:245–268,407–415. -/
theorem normalTailCoreOf_jet_bound {C : PacketCore Tag F n b} {D : PacketData C}
    {p : Fin m} {π : Space p.val} {g : Bool → LiftedFunction Tag (n+k)}
    (X : PacketTailCore C D p π g) {c : ℝ} (hc : 0 ≤ c)
    {R W : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    (hW : (X.demand R hR).Refines W)
    (T : PacketTest F n b W) (E : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) (w : List (ComplexDerivativeSlot (n+k))) (z : ℂ)
    (bound : logPlusNorm (((X.evaluate R hR W hW T E).raw sign α).jet w z) ≤ c) :
    logPlusNorm ((((normalTailCoreOf X).evaluate R hR W hW T E).raw sign α).jet w z) ≤ c := by
  change logPlusNorm (((normalEval X R hR W hW T E).raw sign α).jet w z) ≤ c
  by_cases hp : OnPrefixPath p π α
  · rw [normalEval_jet_on hp]
    exact bound
  · rw [normalEval_jet_off hp]
    exact logPlusNorm_zero.trans_le hc

/-- The normalized full bounds built from the same explicit child bounds.
Source: 03-separation.tex:174–204,238–253; 04-calculus.tex:245–268. -/
def normalTailBoundsOf {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R) {W : PacketRequest m n k b}
    (hW : (T.demand R hR).Refines W) {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (TB : TailBoundsOn (tailRequested p π R) T.atlas A E B
      (fun a => T.evaluate R hR W hW (A.test a) (E a))) :
    TailBoundsOn (tailRequested p π R) (normalTailCoreOf T).atlas A E B
      (fun a => (normalTailCoreOf T).evaluate R hR W hW (A.test a) (E a)) :=
  normalBounds T hR hW A E B TB

/-- Normalization retains the array, prefix raws and both requested orders. -/
theorem normalTailCoreOf_spec {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g) :
    (normalTailCoreOf T).atlas.tree.array = T.atlas.tree.array ∧
      NormalAtlas p π (normalTailCoreOf T).atlas ∧
      (∀ sign α, UnderPrefix p π α →
        (normalTailCoreOf T).atlas.raw sign α = T.atlas.raw sign α) ∧
      (T.KeepsOrders → (normalTailCoreOf T).KeepsOrders) := by
  refine ⟨pathAtlas_array T, pathAtlas_normal T, ?_, fun h => h⟩
  intro sign α h
  exact pathAtlas_raw_on (T := T) (onPrefixPath_of_under h)

/-- Each normalized source is literally a source in the input list, on
the same active subset of the chosen band. All off-path lists are empty.
Source: 03-separation.tex:174–205 and 04-calculus.tex:245–268,407–429. -/
theorem normalTailBoundsOf_source_index {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R) {W : PacketRequest m n k b}
    (hW : (T.demand R hR).Refines W) {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (TB : TailBoundsOn (tailRequested p π R) T.atlas A E B
      (fun a => T.evaluate R hR W hW (A.test a) (E a)))
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : (tailRequested p π R).RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ (tailRequested p π R).derivatives) (direction : DefectDirection (n + k)) :
    let U := (normalTailBoundsOf T hR hW A E B TB).sources i sign j α hα word hw direction
    let V := TB.sources i sign j α hα word hw direction
    ∀ q : Fin U.count, ∃ r : Fin V.count,
      (U.source q).mechanism = (V.source r).mechanism ∧
      (U.source q).cost = (V.source r).cost ∧
      (U.source q).precision = (V.source r).precision ∧
      (U.source q).costLower = (V.source r).costLower ∧ U.active q = V.active r := by
  let V := TB.sources i sign j α hα word hw direction
  suffices h : ∀ U : TailSourcesOn (normalEval T R hR W hW (A.test i) (E i))
      sign j α word direction TB.threshold,
      U = normalSources T hR hW A E B TB i sign j α hα word hw direction →
      ∀ q : Fin U.count, ∃ r : Fin V.count,
        (U.source q).mechanism = (V.source r).mechanism ∧
        (U.source q).cost = (V.source r).cost ∧
        (U.source q).precision = (V.source r).precision ∧
        (U.source q).costLower = (V.source r).costLower ∧ U.active q = V.active r from
    h _ rfl
  intro U hu
  by_cases hp : OnPrefixPath p π ⟨j.castSucc, α⟩
  · rw [normalSources_on (T := T) (TB := TB) hα word hw direction hp] at hu
    subst U
    exact fun q => ⟨q, rfl, rfl, rfl, rfl, rfl⟩
  · rw [normalSources_off (T := T) (TB := TB) hα word hw direction hp] at hu
    subst U
    exact fun q => Fin.elim0 q

/-- The entire source function is inherited on the prefix path. -/
theorem normalTailBoundsOf_sources_on {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R) {W : PacketRequest m n k b}
    (hW : (T.demand R hR).Refines W) {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (TB : TailBoundsOn (tailRequested p π R) T.atlas A E B
      (fun a => T.evaluate R hR W hW (A.test a) (E a)))
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : (tailRequested p π R).RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ (tailRequested p π R).derivatives) (direction : DefectDirection (n + k))
    (hp : OnPrefixPath p π ⟨j.castSucc, α⟩) :
    ((normalTailBoundsOf T hR hW A E B TB).sources i sign j α hα word hw direction).count =
        (TB.sources i sign j α hα word hw direction).count ∧
      HEq ((normalTailBoundsOf T hR hW A E B TB).sources i sign j α hα word hw direction).source
        (TB.sources i sign j α hα word hw direction).source := by
  change (normalSources T hR hW A E B TB i sign j α hα word hw direction).count = _ ∧
    HEq (normalSources T hR hW A E B TB i sign j α hα word hw direction).source _
  rw [normalSources_on (T := T) (TB := TB) hα word hw direction hp]
  exact ⟨rfl, HEq.rfl⟩

/-- Off the prefix path the normalized source list is empty. -/
theorem normalTailBoundsOf_sources_off {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R) {W : PacketRequest m n k b}
    (hW : (T.demand R hR).Refines W) {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (TB : TailBoundsOn (tailRequested p π R) T.atlas A E B
      (fun a => T.evaluate R hR W hW (A.test a) (E a)))
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : (tailRequested p π R).RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ (tailRequested p π R).derivatives) (direction : DefectDirection (n + k))
    (hp : ¬ OnPrefixPath p π ⟨j.castSucc, α⟩) :
    ((normalTailBoundsOf T hR hW A E B TB).sources i sign j α hα word hw direction).count = 0 := by
  change (normalSources T hR hW A E B TB i sign j α hα word hw direction).count = 0
  rw [normalSources_off (T := T) (TB := TB) hα word hw direction hp]
  rfl

/- Proof sketch. New tree: the same array; children `{π_j}` at the path labels of
bands `j < p` (`OnPrefixPath`), the old children at the path labels of bands
`j ≥ p`, `∅` off the path. `children_left_finite` is inherited; `absent_leaf` from
the old one on the path and from `T.prefix_support` off it (a leaf with a nonzero
coefficient has the prefix `π`, hence lies on the path). New raws: the old raws on
the path, the global zero function (representatives `Tag`, domain `univ`) off it;
the root label is on the path, so central, coverage and root identity are the old
ones; `terminal_identity`, `absent_raw`, `raw_independent` from the old atlas on the
path and `0 = 0` off it (a child label off the path has no old child to compare).
Keep `demand`, `growth`, `sideNeed` and their facts. Evaluations: the old ones on
the path (the raws are equal), zero evaluations off the path (domain `univ` at
band labels). Bounds: the old ones on the path labels; off the path the demanded
labels (band `≥ p`, other prefix) have zero jets, zero defects (no sources) and
zero losses, and no demanded transition is off the path (its prefix begins with
`π`), so the truncations at the transitions use unchanged children. -/
/-- Every tail has a normal atlas with the same tree array and the same raws
under the prefix. Source: 03-separation.tex:62–76,238–253. -/
theorem tailNormal_exists {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g) :
    ∃ T' : PacketTailCore C D p π g, T'.atlas.tree.array = T.atlas.tree.array ∧
      NormalAtlas p π T'.atlas ∧
      (∀ sign α, UnderPrefix p π α → T'.atlas.raw sign α = T.atlas.raw sign α) ∧
      (T.KeepsOrders → T'.KeepsOrders) := by
  refine ⟨normalTail T, pathAtlas_array T, pathAtlas_normal T, ?_, fun h => h⟩
  intro sign α h
  exact pathAtlas_raw_on (T := T) (onPrefixPath_of_under h)

end Hilbert16.OwningSymbols
