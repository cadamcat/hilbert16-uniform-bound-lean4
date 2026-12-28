import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNarrowing
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNarrowingThreshold
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningFamily
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningParts
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWeightedChildren
import Hilbert16.CleanRoom.TransferAlgebra
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.Retest.FormalArray
/-! # The terminal children of the owning transition

At the last band the children of a prefix are terminal labels. Their raw functions are the ordinary coefficients of the
packet, read at the ordinary coordinates of the input (`PacketCore.terminal_identity`), and the jets of such a function
are smooth functions of the ordinary coordinates on the coefficient's domain
(`PositiveAnalytic.ordinary_coordinate_jets`). Where the closure of the larger ordinary box of the request lies in the
domains of these coefficients, the jets of the children along the requested words are bounded by one constant at every
evaluated point of the rooms of a family (`PositiveAnalytic.exists_terminal_child_bound`). So the weighted terminal
children lose at most any positive rate of their exponents (`PositiveAnalytic.weighted_terminal_children`), and the
owning data of the members at the last band follow from their cleaned transitions and the domain of an absent zero
child (`PositiveAnalytic.owningMemberInputs_terminal`).
Source: `03-separation.tex:91–98`; `04-calculus.tex:46–77,95–109,141–158,407–415`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation ordinaryLimitTuple)
open scoped BigOperators Topology

/-! ### Terminal labels -/

/-- The ordinary coordinates of a point of the chart. -/
def ordinaryCoordinates (n k : ℕ) : ComplexSpace (n + k) →L[ℂ] ComplexSpace n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd k i)

/-- The jets of a function of the ordinary coordinates are smooth functions of these coordinates. -/
theorem ordinary_coordinate_jets {n k : ℕ} {f : ComplexSpace n → ℂ} {D : Set (ComplexSpace n)} (openD : IsOpen D)
    (hf : AnalyticOnNhd ℂ f D) (w : List (ComplexDerivativeSlot (n + k))) :
    ∃ g : ComplexSpace n → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) g D ∧
      ∀ x : ComplexSpace (n + k), ordinaryCoordinates n k x ∈ D →
        complexIndependentJet w (fun y => f (ordinaryCoordinates n k y)) x = g (ordinaryCoordinates n k x) := by
  let π : ComplexSpace (n + k) →L[ℝ] ComplexSpace n := (ordinaryCoordinates n k).restrictScalars ℝ
  induction w with
  | nil =>
    refine ⟨f, fun y hy => ?_, fun x _ => rfl⟩
    exact ((hf y hy).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  | cons s w ih =>
    obtain ⟨g, smooth, same⟩ := ih
    refine ⟨fun y => fderiv ℝ g y (π (Pi.single s.1 (if s.2 then Complex.I else 1))), ?_, fun x hx => ?_⟩
    · exact (smooth.fderiv_of_isOpen openD (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffOn_const
    · have near : complexIndependentJet w (fun y => f (ordinaryCoordinates n k y)) =ᶠ[𝓝 x] g ∘ π := by
        filter_upwards [π.continuous.continuousAt.preimage_mem_nhds (openD.mem_nhds hx)] with y hy
        exact same y hy
      have diff : DifferentiableAt ℝ g (π x) := (smooth.contDiffAt (openD.mem_nhds hx)).differentiableAt (by simp)
      change fderiv ℝ (complexIndependentJet w fun y => f (ordinaryCoordinates n k y)) x
        (Pi.single s.1 (if s.2 then Complex.I else 1)) = _
      rw [near.fderiv_eq, (diff.hasFDerivAt.comp x π.hasFDerivAt).fderiv]
      rfl

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- **A terminal label on a compact set in its coefficient's domain.** The jets of the raw function of a terminal label
along a finite set of words are bounded by one constant at every evaluated point whose ordinary coordinates lie in a
compact set inside the domain of its ordinary coefficient. -/
theorem exists_terminal_label_bound (K : PacketCore Tag F n b) (sign : Bool) (α : PacketLabel m)
    (h : α.1 = Fin.last m) {Z : Set (ComplexSpace n)} (compact : IsCompact Z)
    (inside : Z ⊆ (K.coefficient sign (α.terminalExponent h)).domain)
    (words : Finset (List (ComplexDerivativeSlot (n + k)))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (D : Set ℂ) (input : ℂ → ComplexSpace (n + k)) (V : LiftedEvaluation (K.raw sign α) D input)
      (z : ℂ), z ∈ D → (fun l => input z (Fin.castAdd k l)) ∈ Z → ∀ w ∈ words, ‖V.jet w z‖ ≤ M := by
  classical
  obtain ⟨p, β⟩ := α
  change p = Fin.last m at h
  subst h
  have inside' : Z ⊆ (K.coefficient sign β).domain := inside
  have dom := (K.coefficient sign β).domain_open
  choose g smooth same using fun w => ordinary_coordinate_jets (k := k) dom (K.coefficient sign β).analytic w
  choose M hM using fun w => compact.exists_bound_of_continuousOn ((smooth w).continuousOn.mono inside')
  refine ⟨∑ w ∈ words, |M w|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun D input V z hz here w hw => ?_⟩
  obtain ⟨U, r, _, zU, _, read⟩ := V.locally_represented z hz
  obtain ⟨at', jets⟩ := read z ⟨zU, hz⟩
  have here' : ordinaryCoordinates n k (input z) ∈ (K.coefficient sign β).domain := inside' here
  have near : (K.raw sign ⟨Fin.last m, β⟩).value r =ᶠ[𝓝 (input z)]
      fun y => (K.coefficient sign β).value (ordinaryCoordinates n k y) := by
    filter_upwards [((K.raw sign ⟨Fin.last m, β⟩).domain_open r).mem_nhds at',
      (ordinaryCoordinates n k).continuous.continuousAt.preimage_mem_nhds (dom.mem_nhds here')] with y h1 h2
    exact K.terminal_identity sign β r y h1 h2
  rw [jets w, (Hilbert16.CleanRoom.Transfers.jet_germ near w).eq_of_nhds, same w _ here']
  exact ((hM w _ here).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun w => |M w|) (fun _ _ => abs_nonneg _) hw)

/-! ### The terminal children of a member -/

section Member

variable {K : PacketCore Tag F n b} {O : PacketRequest m n k b} {ι : Type} {fam : ControlledPacketTests F b O ι}
  {E : ∀ q, PacketEvaluation K (fam.test q)}

/-- **The terminal children are bounded on a fitting room.** At the last band, where the closure of the larger ordinary
box of the request lies in the domains of the ordinary coefficients of the children `c ∈ P` of a prefix, the jets of
these children along every requested word are bounded by one constant at every point of the rooms of a family where they
are evaluated. -/
theorem exists_terminal_child_bound (sign : Bool) (j : Fin m) (hj : j.val + 1 = m) (α : Space j.val) (P : Finset ℝ)
    (fits : ∀ c ∈ P, ∀ h : (PacketLabel.child j α c).1 = Fin.last m,
      closure O.ordinary.larger ⊆ (K.coefficient sign ((PacketLabel.child j α c).terminalExponent h)).domain) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q, ∀ c ∈ P, ∀ (sign' : Bool) (j' : Fin m) (z : ℂ),
      z ∈ ((fam.test q).geometry.room sign' j').domain → z ∈ (E q).domain sign (PacketLabel.child j α c) →
        ∀ w ∈ O.derivatives, ‖((E q).raw sign (PacketLabel.child j α c)).jet w z‖ ≤ M := by
  classical
  have top : ∀ c, (PacketLabel.child j α c).1 = Fin.last m := fun c => Fin.ext hj
  have each : ∀ c ∈ P, ∃ M : ℝ, 0 ≤ M ∧ ∀ (D : Set ℂ) (input : ℂ → ComplexSpace (n + k))
      (V : LiftedEvaluation (K.raw sign (PacketLabel.child j α c)) D input) (z : ℂ), z ∈ D →
        (fun l => input z (Fin.castAdd k l)) ∈ closure O.ordinary.larger → ∀ w ∈ O.derivatives, ‖V.jet w z‖ ≤ M :=
    fun c hc => exists_terminal_label_bound K sign _ (top c) O.ordinary.larger_compact_closure (fits c hc (top c))
      O.derivatives
  choose! M M0 bound using each
  refine ⟨∑ c ∈ P, M c, Finset.sum_nonneg fun c hc => M0 c hc, fun q c hc sign' j' z room here w hw => ?_⟩
  have ordinary : (fun l => (fam.test q).input z (Fin.castAdd k l)) = (fam.test q).ordinary.value z :=
    funext fun l => Fin.append_left _ _ _
  refine (bound c hc _ _ ((E q).raw sign (PacketLabel.child j α c)) z here ?_ w hw).trans
    (Finset.single_le_sum (f := M) (fun c hc => M0 c hc) hc)
  rw [ordinary]
  exact subset_closure ((fam.test q).room_ordinary_range room).2

/-- **The weighted terminal children of a member.** At the last band, where the room of the request fits the
coefficients of the positive children of the truncation of the owning transition `⟨sign, j, 0, Mb⟩`, the weighted
positive children lose at most any positive rate `ρ` of their exponents along every requested word, past one threshold
in the expressions of the family. -/
theorem weighted_terminal_children (Bd : DifferentiatedPacketBounds fam E) (sign : Bool) (j : Fin m)
    (hj : j.val + 1 = m) {Mb : ℝ} (ht : (⟨sign, j, 0, Mb⟩ : TransitionRequest m) ∈ O.transitions) {ρ : ℝ}
    (hρ : 0 < ρ)
    (fits : ∀ c ∈ (Bd.transition _ ht).truncation.terms.filter (0 < ·),
      ∀ h : (PacketLabel.child j 0 c).1 = Fin.last m,
        closure O.ordinary.larger ⊆ (K.coefficient sign ((PacketLabel.child j 0 c).terminalExponent h)).domain) :
    ∃ (Mc : ℝ) (Hw : RateThreshold m), 0 ≤ Mc ∧ (∀ e ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q, ∀ c ∈ (Bd.transition _ ht).truncation.terms.filter (0 < ·),
        ∀ z ∈ (fam.test q).admittedRegion Bd.threshold sign j .fringe, Hw.Ready (fam.test q).path z.re →
        ∀ w ∈ O.derivatives,
          ‖((wordSplits w).map fun qp => transitionWeightJet (E q) sign j c qp.1 z *
            ((E q).raw sign (PacketLabel.child j 0 c)).jet qp.2 z).sum‖ ≤
              Mc * Real.exp (-(c - ρ) * (((fam.test q).geometry.determination sign j).scale j z).re) := by
  obtain ⟨M, M0, bound⟩ := exists_terminal_child_bound (fam := fam) (E := E) sign j hj 0 _ fits
  have hη : 0 < ρ / 2 := half_pos hρ
  have narrowed : ∀ q, ∀ c ∈ (Bd.transition _ ht).truncation.terms.filter (0 < ·),
      ∀ z ∈ (fam.test q).admittedRegion Bd.threshold sign j .fringe, ∀ word ∈ O.derivatives,
        ‖((E q).raw sign (PacketLabel.child j 0 c)).jet word z‖ ≤
          M * Real.exp (ρ / 2 * (((fam.test q).geometry.determination sign j).scale j z).re) := by
    intro q c hc z hz word hword
    have room := (fam.test q).admittedRegion_subset_domain Bd.threshold sign j .fringe hz
    have dom : z ∈ (E q).domain sign (PacketLabel.child j 0 c) :=
      (transition_paid_domains (⟨sign, j, 0, Mb⟩ : TransitionRequest m) _
        ((Bd.transition _ ht).evaluation q) hz).2 c (Finset.mem_filter.mp hc).1
    have hX := (scale_re_pos_of_room (fam.test q).geometry (le_refl j) room).le
    calc ‖((E q).raw sign (PacketLabel.child j 0 c)).jet word z‖ ≤ M := bound q c hc sign j z room dom word hword
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * Real.exp (ρ / 2 * (((fam.test q).geometry.determination sign j).scale j z).re) :=
        mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hη.le hX)) M0
  obtain ⟨Mc, Hw, hMc, hHw, hw⟩ :=
    weighted_children_of_narrowed Bd sign j 0 _ hη M0 Bd.threshold_expressions narrowed
  refine ⟨Mc, Hw, hMc, hHw, fun q c hc z hz hr w hw' => ?_⟩
  have hbound := hw q c hc z hz hr w hw'
  rwa [show 2 * (ρ / 2) = ρ by ring] at hbound

end Member

/-! ### The members at the last band -/

section Members

variable {C : PacketCore Tag F n b} {s : ℕ} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {O R' : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι)
  (E : ∀ i q, PacketEvaluation (A.core i) (fam.test q)) (Bd : ∀ i, DifferentiatedPacketBounds fam (E i))

/-- The weighted positive children of each member, each past its own threshold in the expressions of the family, give
them for all members past one threshold, along every word up to a length which the request asks. -/
theorem weighted_members (sign : Bool) (j : Fin m) {Mb : ℝ}
    (ht : (⟨sign, j, 0, Mb⟩ : TransitionRequest m) ∈ O.transitions) (N : ℕ)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → w ∈ O.derivatives) {ρ : ℝ}
    (each : ∀ i, ∃ (Mc : ℝ) (Hw : RateThreshold m), 0 ≤ Mc ∧
      (∀ e ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q, ∀ c ∈ ((Bd i).transition _ ht).truncation.terms.filter (0 < ·),
        ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe, Hw.Ready (fam.test q).path z.re →
        ∀ w ∈ O.derivatives,
          ‖((wordSplits w).map fun qp => transitionWeightJet (E i q) sign j c qp.1 z *
            ((E i q).raw sign (PacketLabel.child j 0 c)).jet qp.2 z).sum‖ ≤
              Mc * Real.exp (-(c - ρ) * (((fam.test q).geometry.determination sign j).scale j z).re)) :
    ∃ (Mc : ℝ) (Hw : RateThreshold m), 0 ≤ Mc ∧
      (∀ e ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q i, ∀ c ∈ ((Bd i).transition _ ht).truncation.terms.filter (0 < ·),
        ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe, Hw.Ready (fam.test q).path z.re →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          ‖((wordSplits w).map fun qp => transitionWeightJet (E i q) sign j c qp.1 z *
            ((E i q).raw sign (PacketLabel.child j 0 c)).jet qp.2 z).sum‖ ≤
              Mc * Real.exp (-(c - ρ) * (((fam.test q).geometry.determination sign j).scale j z).re) := by
  classical
  choose Mc Hw hMc hHw hw using each
  refine ⟨∑ i, Mc i, ⟨(List.finRange s).flatMap fun i => (Hw i).comparisons⟩,
    Finset.sum_nonneg fun i _ => hMc i, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp he
    exact hHw i e hi
  · intro q i c hc z hz hr w hwl
    have rI : (Hw i).Ready (fam.test q).path z.re := fun e he =>
      hr e (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, he⟩)
    refine (hw i q c hc z hz rI w (words w hwl)).trans ?_
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hMc i) (Finset.mem_univ i))
      (Real.exp_pos _).le

/-- **The members' owning data at the last band.** At the last band, on the weakening of a family on which every member
has differentiated bounds at the zero-prefix transition `⟨sign, j, 0, Mb⟩` at a deeper budget `Mb ≥ max 0 M + 1`, with
every word up to the weakened request's longest, and whose request's room fits the coefficients of the positive children
of the members' truncations: the members' owning data at the budget `M` hold, given the cleaned transitions of the
members and the domain of the zero child on the fringe where it is not in the tree. -/
theorem owningMemberInputs_terminal (h : R'.Refines O) (htay : R'.taylorOrder = O.taylorOrder)
    (H : RegularOperation A B) (sign : Bool) (j : Fin m) (hj : j.val + 1 = m) {M Mb : ℝ}
    (hMb : max 0 M + 1 ≤ Mb) (ht : (⟨sign, j, 0, Mb⟩ : TransitionRequest m) ∈ O.transitions)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length → w ∈ O.derivatives)
    (zero : ∀ i q, ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
      0 ∉ (A.core i).tree.children sign j 0 → z ∈ (E i q).domain sign (PacketLabel.child j 0 0))
    (cleaned : ∀ i, ∃ (Kc : ℝ) (Hc : RateThreshold m), 0 ≤ Kc ∧
      (∀ e ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      Cleanup.CleanedTransition fam (E i) ⟨sign, j, 0, Mb⟩ ((Bd i).transition _ ht).truncation.terms Kc Hc)
    (fits : ∀ i, ∀ c ∈ ((Bd i).transition _ ht).truncation.terms.filter (0 < ·),
      ∀ hc : (PacketLabel.child j 0 c).1 = Fin.last m,
        closure O.ordinary.larger ⊆
          ((A.core i).coefficient sign ((PacketLabel.child j 0 c).terminalExponent hc)).domain) :
    OwningMemberInputs (fam.weaken h htay) (fun i q => (E i q).weaken h) H sign j M := by
  obtain ⟨hcg, -⟩ := childrenGap_spec (fun i => ((Bd i).transition _ ht).truncation)
  exact owningMemberInputs_of_cleaned fam h htay E Bd H sign j hMb ht words zero cleaned
    (weighted_members fam E Bd sign j ht _ words fun i =>
      weighted_terminal_children (Bd i) sign j hj ht (owningChildRate_pos H M _ hcg) (fits i))

end Members

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.ordinary_coordinate_jets
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.exists_terminal_label_bound
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.exists_terminal_child_bound
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.weighted_terminal_children
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.weighted_members
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.owningMemberInputs_terminal
