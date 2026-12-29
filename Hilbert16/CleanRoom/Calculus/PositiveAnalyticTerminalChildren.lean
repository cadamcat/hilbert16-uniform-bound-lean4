import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWeightedChildren
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNarrowingThreshold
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

end Member

/-! ### The members at the last band -/

section Members

variable {C : PacketCore Tag F n b} {s : ℕ} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {O R' : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι)
  (E : ∀ i q, PacketEvaluation (A.core i) (fam.test q)) (Bd : ∀ i, DifferentiatedPacketBounds fam (E i))

end Members

end Hilbert16.CleanRoom.PositiveAnalytic
