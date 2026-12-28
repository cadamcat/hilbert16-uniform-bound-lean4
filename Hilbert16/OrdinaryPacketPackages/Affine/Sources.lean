import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Defects
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Jets
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
import Hilbert16.PacketCalculus.LiftedDerivatives
/-!
# Source decompositions under an affine ordinary change

A defect of a pulled-back evaluation is a fixed real combination of old defects
along the expansions of its word, in the image slots or along the path. Scaling
the old source terms by these coefficients gives a source decomposition of the
new defect with the same mechanisms, costs and precisions.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} (b c : Space n)
  (L : Space n ≃L[ℝ] Space n)

local notation "Slot" => ComplexDerivativeSlot (n + k)


/-- An evaluation jet is real-differentiable where its domain is open and the
path input is real-differentiable. -/
theorem liftedJet_differentiableAt {d : ℕ} {g : LiftedFunction Tag d}
    {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (E : LiftedEvaluation g D input) {U : Set ℂ} (hU : IsOpen U) (hUD : U ⊆ D) {z : ℂ}
    (hz : z ∈ U) (hinput : DifferentiableAt ℝ input z)
    (word : List (ComplexDerivativeSlot d)) :
    DifferentiableAt ℝ (E.jet word) z := by
  obtain ⟨W, r, hW, hWz, _htag, hlocal⟩ := E.locally_represented z (hUD hz)
  have hmem : input z ∈ g.domain r := (hlocal z ⟨hWz, hUD hz⟩).1
  have hfun : E.jet word =ᶠ[𝓝 z]
      fun w => complexIndependentJet word (g.value r) (input w) := by
    filter_upwards [(hW.inter hU).mem_nhds ⟨hWz, hz⟩] with w hw
    exact (hlocal w ⟨hw.1, hUD hw.2⟩).2 word
  have hjet : DifferentiableAt ℝ (complexIndependentJet word (g.value r)) (input z) :=
    ((Hilbert16.PacketCalculus.independentJet_smooth (g.domain_open r) (g.smooth r) word).contDiffAt
      ((g.domain_open r).mem_nhds hmem)).differentiableAt (by simp)
  exact ((hjet.comp z hinput).hasFDerivAt.congr_of_eventuallyEq hfun).differentiableAt

/-- The packet input is real-differentiable on the common domain of the
ordinary test and the free logarithms. -/
theorem testInput_differentiableAt {R : PacketRequest m n k b} (T : PacketTest F n b R) {z : ℂ}
    (hz : z ∈ T.ordinary.domain ∩ T.path.domain) :
    DifferentiableAt ℝ T.input z := by
  have hord : DifferentiableAt ℝ T.ordinary.value z :=
    (((T.ordinary.holomorphic z hz.1).differentiableAt).hasFDerivAt.restrictScalars
      ℝ).differentiableAt
  have hfree : DifferentiableAt ℝ T.path.freeLog z :=
    (((T.path.freeLog_analytic z hz.2).differentiableAt).hasFDerivAt.restrictScalars
      ℝ).differentiableAt
  rw [differentiableAt_pi]
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simpa [PacketTest.input, Fin.append_left] using (differentiableAt_pi.mp hord) i
  · intro i
    have hlogi : DifferentiableAt ℝ (fun w => T.path.freeLog w i) z :=
      (differentiableAt_pi.mp hfree) i
    have hexp : DifferentiableAt ℝ Complex.exp (T.path.freeLog z i) :=
      (((Complex.differentiable_exp.differentiableAt (x := T.path.freeLog z i) :
          DifferentiableAt ℂ Complex.exp (T.path.freeLog z i)).hasFDerivAt).restrictScalars
        ℝ).differentiableAt
    have hcomp : DifferentiableAt ℝ (fun w => Complex.exp (T.path.freeLog w i)) z :=
      hexp.comp z hlogi
    simpa [PacketTest.input, Fin.append_right] using hcomp

/-- A band room is open. -/
theorem bandRoomDomain_open {sign : Bool} (B : BandRoom sign) : IsOpen B.domain := by
  have hre : Continuous fun z : ℂ => z.re := Complex.continuous_re
  have hheight : Continuous fun z : ℂ => signedHeight sign z :=
    continuous_const.mul Complex.continuous_im
  have hset : B.domain =
      {z : ℂ | B.start < z.re} ∩
        ({z | B.lower z.re < signedHeight sign z} ∩
          {z | signedHeight sign z < B.upper z.re}) := by
    ext z
    simp [BandRoom.domain]
  rw [hset]
  exact (isOpen_lt continuous_const hre).inter
    ((isOpen_lt (B.continuous_lower.comp hre) hheight).inter
      (isOpen_lt hheight (B.continuous_upper.comp hre)))

/-- The old direction indexed by an optional image slot. -/
def dirOf : Option (Fin (n + k)) → DefectDirection (n + k)
  | none => .path
  | some j => .independent j

/-- The coefficient of an old defect in the expansion of a new one. -/
def defectCoeff : DefectDirection (n + k) → (w : List Slot) →
    Option (Fin (n + k)) × (Fin w.length → Slot) → ℝ
  | .independent j, w, (some j', τ) => indexCoeff L j j' * wordCoeff L w (List.ofFn τ)
  | .path, w, (none, τ) => wordCoeff L w (List.ofFn τ)
  | _, _, _ => 0

theorem defectCoeff_ne_zero {d : DefectDirection (n + k)} {w : List Slot}
    {p : Option (Fin (n + k)) × (Fin w.length → Slot)} (h : defectCoeff L d w p ≠ 0) :
    wordCoeff L w (List.ofFn p.2) ≠ 0 := by
  obtain ⟨o, τ⟩ := p
  cases d with
  | independent j =>
    cases o with
    | none => exact absurd rfl h
    | some j' => exact right_ne_zero_of_mul h
  | path =>
    cases o with
    | none => exact h
    | some j' => exact absurd rfl h

/-- The defect of a pulled-back evaluation, expanded in old defects. -/
theorem liftedDefect_pull {g : LiftedFunction Tag (n + k)} {D : Set ℂ}
    {input input' : ℂ → ComplexSpace (n + k)}
    (hinput : ∀ z, complexAffinePacketInput k b c L (input' z) = input z)
    (V : LiftedEvaluation g D input) (w : List Slot) (d : DefectDirection (n + k)) (z : ℂ)
    (hdiff : ∀ word : List Slot, DifferentiableAt ℝ (V.jet word) z) :
    liftedDefect (pullLifted b c L hinput V) w d z =
      ∑ p : Option (Fin (n + k)) × (Fin w.length → Slot),
        (defectCoeff L d w p : ℂ) * liftedDefect V (List.ofFn p.2) (dirOf p.1) z := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  cases d with
  | independent j =>
    simp only [liftedDefect, pullLifted_jet, defectCoeff, Complex.ofReal_zero, zero_mul,
      Finset.sum_const_zero, zero_add, dirOf]
    rw [expand_defect_independent]
    refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun τ _ => ?_
    push_cast
    ring
  | path =>
    simp only [liftedDefect, pullLifted_jet, defectCoeff, Complex.ofReal_zero, zero_mul,
      Finset.sum_const_zero, add_zero, dirOf]
    exact expand_defect_path L V.jet w z (fun σ => hdiff _)

variable {C : PacketCore Tag F n b}

/-- Atoms of the transported core are atoms of the old core. -/
def oldAtom : PacketAtom (affineCore b c L C) → PacketAtom C
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign j l => .background sign j l
  | .logarithm sign j l => .logarithm sign j l
  | .cutoff r => .cutoff r

variable {R : PacketRequest m n k b} {T : PacketTest F n b R}

theorem oldAtom_domain (E : PacketEvaluation C T) (a : PacketAtom (affineCore b c L C)) :
    a.domain (pullEvaluation b c L E) = (oldAtom b c L a).domain E := by
  cases a <;> rfl

theorem oldAtom_lift (E : PacketEvaluation C T) (a : PacketAtom (affineCore b c L C)) :
    (a.evaluation (pullEvaluation b c L E)).lift = ((oldAtom b c L a).evaluation E).lift := by
  cases a <;> rfl

theorem oldAtom_liftedDefect (E : PacketEvaluation C T) (a : PacketAtom (affineCore b c L C))
    (w : List Slot) (d : DefectDirection (n + k)) (z : ℂ)
    (hdiff : ∀ word : List Slot, DifferentiableAt ℝ (((oldAtom b c L a).evaluation E).jet word) z) :
    liftedDefect (a.evaluation (pullEvaluation b c L E)) w d z =
      ∑ p : Option (Fin (n + k)) × (Fin w.length → Slot),
        (defectCoeff L d w p : ℂ) *
          liftedDefect ((oldAtom b c L a).evaluation E) (List.ofFn p.2) (dirOf p.1) z := by
  cases a <;>
    exact liftedDefect_pull b c L (pullPacketTest_input b c L T) _ w d z hdiff

/-- Source mechanisms of the old core are mechanisms of the transported core. -/
def newMechanism {j : Fin m} : SourceMechanism C j → SourceMechanism (affineCore b c L C) j
  | .cutoff r node hr hd hl cos hc => .cutoff r node hr hd hl cos hc
  | .join i hi => .join i hi

theorem newMechanism_baseline {j : Fin m} (μ : SourceMechanism C j) (sign : Bool) :
    (newMechanism b c L μ).baseline sign (pullPacketTest b c L T) = μ.baseline sign T := by
  cases μ with
  | cutoff r node hr hd hl cos hc => cases cos <;> rfl
  | join i hi => rfl

theorem newMechanism_joinIndex {j : Fin m} (μ : SourceMechanism C j) :
    (newMechanism b c L μ).joinIndex = μ.joinIndex := by
  cases μ <;> rfl

theorem region_subset_newMechanism {j : Fin m} (μ : SourceMechanism C j) (E : PacketEvaluation C T)
    (sign : Bool) :
    μ.region E sign ⊆ (newMechanism b c L μ).region (pullEvaluation b c L E) sign := by
  cases μ with
  | cutoff r node hr hd hl cos hc =>
    rintro z ⟨hz, hs⟩
    exact ⟨hz, (exists_expandJet_single_ne L (E.cutoff r).jet z).mpr hs⟩
  | join i hi => exact fun z hz => hz

/-- An old source term scaled by a nonzero real coefficient, on the pulled evaluation. -/
def scaleSource {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (a : ℝ) (ha : a ≠ 0) (S : PacketSource E sign j H) :
    PacketSource (pullEvaluation b c L E) sign j H where
  mechanism := newMechanism b c L S.mechanism
  value z := (a : ℂ) * S.value z
  support := by
    intro z hz
    have hv : S.value z ≠ 0 := right_ne_zero_of_mul hz
    exact region_subset_newMechanism b c L S.mechanism E sign (S.support hv)
  cost := S.cost
  costLower := S.costLower
  costLower_positive := S.costLower_positive
  cost_comparison := by
    intro z hz hready hv
    rw [newMechanism_baseline]
    exact S.cost_comparison z hz hready (right_ne_zero_of_mul hv)
  cost_positive := fun z hz hready hv => S.cost_positive z hz hready (right_ne_zero_of_mul hv)
  prefactor := |a| * S.prefactor
  prefactor_positive := mul_pos (abs_pos.mpr ha) S.prefactor_positive
  precision := S.precision
  precision_positive := S.precision_positive
  estimate := by
    intro z hz hready
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (S.estimate z hz hready) (abs_nonneg a)

/-- The old defect index set with nonzero coefficient. -/
abbrev DefectIndex (d : DefectDirection (n + k)) (w : List Slot) :=
  {p : Option (Fin (n + k)) × (Fin w.length → Slot) // defectCoeff L d w p ≠ 0}

theorem sum_eq_sum_defectIndex {d : DefectDirection (n + k)} {w : List Slot}
    (f : Option (Fin (n + k)) × (Fin w.length → Slot) → ℂ) :
    ∑ p, (defectCoeff L d w p : ℂ) * f p =
      ∑ p : DefectIndex L d w, (defectCoeff L d w p.1 : ℂ) * f p.1 := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun p => defectCoeff L d w p ≠ 0)
    (by simp) (fun p => (defectCoeff L d w p : ℂ) * f p)]
  refine (Finset.sum_filter_of_ne fun p _ hp => ?_).symm
  intro h
  exact hp (by rw [h]; simp)

/-- The affine transport keeps the owning region and the label of each source.
Source: 03-separation.tex:91–147,174–205. -/
theorem oldAtom_sourceRegion (a : PacketAtom (affineCore b c L C)) (H : RateThreshold m)
    (sign : Bool) (j : Fin m) :
    (pullPacketTest b c L T).sourceRegion H sign j a =
      T.sourceRegion H sign j (oldAtom b c L a) := by
  cases a <;> rfl

/-- A source decomposition of the pulled defect from old decompositions. -/
def pullDecomposition {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {a' : PacketAtom (affineCore b c L C)} {w : List Slot} {d : DefectDirection (n + k)}
    {H : RateThreshold m}
    (S : ∀ p : DefectIndex L d w,
      SourceDecomposition E sign j (oldAtom b c L a') (List.ofFn p.1.2) (dirOf p.1.1) H)
    (ha : RequestedSourceObject R sign j (oldAtom b c L a'))
    (hdom : T.sourceRegion H sign j (oldAtom b c L a') ⊆ (oldAtom b c L a').domain E) :
    SourceDecomposition (pullEvaluation b c L E) sign j a' w d H where
  count := Fintype.card (Σ p : DefectIndex L d w, Fin (S p).count)
  source q :=
    scaleSource b c L (defectCoeff L d w ((Fintype.equivFin _).symm q).1.1)
      ((Fintype.equivFin _).symm q).1.2 ((S ((Fintype.equivFin _).symm q).1).source
        ((Fintype.equivFin _).symm q).2)
  atom_domain := by
    rw [oldAtom_domain, oldAtom_sourceRegion]
    exact hdom
  exact_sum := by
    intro z hz
    rw [oldAtom_sourceRegion] at hz
    have hopen : IsOpen ((oldAtom b c L a').domain E) := by
      rcases ha with ⟨α, he, _⟩ | ⟨l, he⟩ | ⟨l, α, he, _⟩
      · rw [he]
        exact E.domain_open _ _
      · rw [he]
        exact bandRoomDomain_open _
      · rw [he]
        exact E.backgroundRawDomain_open _ _ _
    have hdiff : ∀ word : List Slot,
        DifferentiableAt ℝ (((oldAtom b c L a').evaluation E).jet word) z :=
      fun word => liftedJet_differentiableAt _ hopen (Set.Subset.refl _) ( hdom hz)
        (testInput_differentiableAt b T ⟨(T.room_ordinary_range hz.1.1.1).1,
          T.geometry.path_domain sign j hz.1.1.1⟩) word
    rw [oldAtom_liftedDefect b c L E a' w d z hdiff, sum_eq_sum_defectIndex]
    refine Eq.trans ?_ (Fintype.sum_equiv (Fintype.equivFin
      (Σ p : DefectIndex L d w, Fin (S p).count)).symm _
      (fun x : (Σ p : DefectIndex L d w, Fin (S p).count) =>
        (defectCoeff L d w x.1.1 : ℂ) * ((S x.1).source x.2).value z) (fun q => rfl)).symm
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    change _ = ∑ y, (defectCoeff L d w p.1 : ℂ) * ((S p).source y).value z
    rw [← Finset.mul_sum, (S p).exact_sum z hz]
  root_count := by
    intro hj
    rw [Fintype.card_sigma]
    exact Finset.sum_eq_zero fun p _ => by simp [(S p).root_count hj]

end Hilbert16.OrdinaryPacketPackages
