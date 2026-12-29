import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecutResponse
/-! # Joint recut of datum laws at requests fixed by the cuts -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open Hilbert16.InversePackets.DatumEstimates

open private productOfInside from Hilbert16.CleanRoom.Tools.JointLawGrowthRecut

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin s → FrameAtom C}

/-- Given a request whose refinements are fixed by the room cuts, the old plan
proposes the same member requests for the restricted datums. -/
theorem jointLaw_on_product (D : ProductRoom C)
    (room : ∀ e, ProductRoom (Y e).core) (free : ∀ e, (room e).free = D.free)
    (points : ∀ e, PacketRegimeWitness (room e).core)
    (cofinal : ∀ R : PacketRequest m n k b, ∃ L, PaysFiniteRequest R L ∧
      ∀ Q : PacketRequest m n k b, L.Refines Q → ∀ e, (room e).cut Q = Q)
    (old : JointLaw C Y) :
    JointLaw D.core (fun e => productAtom (Y e) D (room e) (free e)) := by
  obtain ⟨P, receipts, oldPlan⟩ := old
  let P' := fun e => (room e).restrictedData (P e) (points e)
  have receipt' (e : Fin s) : DatumReceipts (P' e) := by
    obtain ⟨⟨path⟩, cuts, rebase, growth, full⟩ := receipts e
    obtain ⟨stored, domains⟩ := (room e).restrictedData_sourceRetention (P e) (points e) cuts rebase
    refine ⟨restriction_complexSupply (room e) (P e) (points e) path, stored, domains, ?_,
      fullForwardData_restrictedData (room e) (P e) (points e) full⟩
    intro history label refined
    exact (room e).toLabelGrowth (growth history label refined)
  refine ⟨P', receipt', fun R => ?_⟩
  obtain ⟨L, hRL, stable⟩ := cofinal R
  obtain ⟨W, Q, fit, order, hW, hQ, complete, respond⟩ := oldPlan L
  have fixed (e : Fin s) : (room e).cut (Q e) = Q e := stable (Q e) (hQ e) e
  have fit' (e : Fin s) : ((P' e).plan (Q e)).working.Refines W := by
    change ((P e).plan ((room e).cut (Q e))).working.Refines W
    rw [fixed e]
    exact fit e
  have order' (e : Fin s) : ((P' e).plan (Q e)).working.taylorOrder = W.taylorOrder := by
    change ((P e).plan ((room e).cut (Q e))).working.taylorOrder = W.taylorOrder
    rw [fixed e]
    exact order e
  refine ⟨W, Q, fit', order', hRL.trans hW, fun e => hRL.refines.trans (hQ e), complete, ?_⟩
  intro ι A covers rooms seed aligned cutoffs cap taylor
  have admit (e : Fin s) (Q' : PacketRequest m n k b)
      (fe : ((P e).plan Q').working.Refines W)
      (te : ((P e).plan Q').working.taylorOrder = W.taylorOrder)
      (ce : (A.weaken fe te).Covers ((P e).plan Q').comparisons)
      (re : (P e).familyRooms Q' ι (A.weaken fe te))
      (eq : Q' = Q e) :
      (A.weaken (fit e) (order e)).Covers ((P e).plan (Q e)).comparisons ∧
        (P e).familyRooms (Q e) ι (A.weaken (fit e) (order e)) := by
    subst Q'
    exact ⟨ce, re⟩
  have admitted (e : Fin s) := admit e ((room e).cut (Q e)) (fit' e) (order' e)
    (covers e) (rooms e) (fixed e)
  obtain ⟨far, hfar, joint⟩ := respond ι A (fun e => (admitted e).1) (fun e => (admitted e).2)
    (fun e i => (room e).ofFlagEval (seed e i)) aligned cutoffs cap taylor
  exact ⟨far, hfar, product_jointResponse D room free hRL.refines joint⟩

private theorem ordinaryRoom_eq {O P : OrdinaryRoom n b}
    (small : O.smaller = P.smaller) (large : O.larger = P.larger) (slack : O.slack = P.slack) :
    O = P := by
  cases O
  cases P
  congr

private theorem slack_le_of_larger_subset (j : Fin n) (O : OrdinaryRoom n b)
    {ρ : ℝ} (pos : 0 < ρ) (h : O.larger ⊆ Metric.ball (fun i => (b i : ℂ)) ρ) :
    O.slack ≤ ρ := by
  by_contra! tooLarge
  let δ := (ρ + O.slack) / 2
  have δpos : 0 ≤ δ := by dsimp [δ]; linarith
  let x : ComplexSpace n := fun i => (b i : ℂ) + (δ : ℂ)
  have coord (i : Fin n) : dist (x i) (b i : ℂ) = δ := by
    rw [Complex.dist_eq]
    change ‖(b i : ℂ) + (δ : ℂ) - (b i : ℂ)‖ = δ
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg δpos]
  have xmem : x ∈ Metric.ball (fun i => (b i : ℂ)) O.slack := by
    rw [Metric.mem_ball, dist_pi_lt_iff O.slack_positive]
    intro i
    rw [coord]
    dsimp [δ]
    linarith
  have xlarge := O.slack_ball _ (subset_closure O.contains_germ) xmem
  have close := (dist_pi_lt_iff pos).mp (Metric.mem_ball.mp (h xlarge)) j
  rw [coord] at close
  dsimp [δ] at close
  linarith

/-- In positive ordinary dimension, a single smaller ordinary request makes
all later member requests fixed points of the chosen product cuts. -/
theorem cofinal_product_cuts (j : Fin n) (room : ∀ e, ProductRoom (Y e).core)
    (R : PacketRequest m n k b) :
    ∃ L, PaysFiniteRequest R L ∧ ∀ Q : PacketRequest m n k b, L.Refines Q → ∀ e, (room e).cut Q = Q := by
  let radii : Fin (s + 1) → ℝ := Fin.lastCases 1 (fun e => (room e).radius)
  let ρ := Finset.univ.inf' Finset.univ_nonempty radii
  have ρpos : 0 < ρ := by
    apply (Finset.lt_inf'_iff _).mpr
    intro e _
    induction e using Fin.lastCases with
    | last => simp [radii]
    | cast e => simpa [radii] using (room e).radius_pos
  have ρle (e : Fin s) : ρ ≤ (room e).radius := by
    simpa [radii] using Finset.inf'_le radii (Finset.mem_univ e.castSucc)
  let O := ballRoom R.ordinary (ρ / 2) (by linarith)
  let L := requestWithRoom R O
  refine ⟨L, ⟨refines_requestWithRoom (R.refines_refl) _ _ Set.inter_subset_left Set.inter_subset_left,
    fun _ h => h, le_rfl, le_rfl⟩, ?_⟩
  intro Q hQ e
  have larger : Q.ordinary.larger ⊆ Metric.ball (fun i => (b i : ℂ)) ρ := by
    intro x hx
    have mem : x ∈ R.ordinary.larger ∩ Metric.ball (fun i => (b i : ℂ)) (2 * (ρ / 2)) :=
      hQ.2.2.2.2.2.2.2.2.2.2.2.2.1 hx
    simpa only [mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using mem.2
  have small : Q.ordinary.smaller ⊆ Metric.ball (fun i => (b i : ℂ)) (room e).radius :=
    subset_closure.trans (Q.ordinary.closure_inside.trans (larger.trans (Metric.ball_subset_ball (ρle e))))
  have large : Q.ordinary.larger ⊆ Metric.ball (fun i => (b i : ℂ)) (2 * (room e).radius) :=
    larger.trans (Metric.ball_subset_ball (by linarith [ρle e]))
  have slack := (slack_le_of_larger_subset j Q.ordinary ρpos larger).trans (ρle e)
  have eq : ballRoom Q.ordinary (room e).radius (room e).radius_pos = Q.ordinary :=
    ordinaryRoom_eq (Set.inter_eq_left.mpr small) (Set.inter_eq_left.mpr large) (min_eq_left slack)
  change requestWithRoom Q (ballRoom Q.ordinary (room e).radius (room e).radius_pos) = Q
  rw [eq, requestWithRoom_self]

/-- Every member of a joint law can be restricted to its smaller product room
when the ordinary coordinates are nonempty. -/
theorem jointLaw_on_product_of_coordinate (j : Fin n) (D : ProductRoom C)
    (room : ∀ e, ProductRoom (Y e).core) (free : ∀ e, (room e).free = D.free)
    (points : ∀ e, PacketRegimeWitness (room e).core) (old : JointLaw C Y) :
    JointLaw D.core (fun e => productAtom (Y e) D (room e) (free e)) :=
  jointLaw_on_product D room free points (cofinal_product_cuts j room) old

/-- Lift the whole list's law to the same recut used by the real operation. -/
theorem jointLaw_recut (j : Fin n) {U : Set (Space n)} {V : Set (Space k)}
    (context : Inside C U V) (inside : ∀ e, Inside (Y e).core U V) (nonempty : V.Nonempty)
    (points : ∀ e, PacketRegimeWitness (recut (Y e).core U V (inside e))) (old : JointLaw C Y) :
    JointLaw (recut C U V context) (fun e => recutAtom (Y e) context (inside e)) := by
  let D := productOfInside context nonempty
  let room := fun e => productOfInside (inside e) nonempty
  exact jointLaw_on_product_of_coordinate j D room (fun _ => rfl) points old

private theorem value_eq_on_frame {g g' : LiftedFunction Tag (n + k)} {l l' : Tag}
    {x : ComplexSpace (n + k)} (function : g = g') (lift : l = l')
    (a : RepresentativeAt g l x) (a' : RepresentativeAt g' l' x) : a.value = a'.value := by
  subst g'
  subst l'
  exact g.overlap a.representative a'.representative
    (a.same_lift.trans a'.same_lift.symm) ⟨a.contains, a'.contains⟩

private def frame_recut_regime (X : FrameAtom C) {U : Set (Space n)} {V : Set (Space k)}
    (context : Inside C U V) (inside : Inside X.core U V)
    (B : PacketRegimeWitness (recut C U V context)) : PacketRegimeWitness (recut X.core U V inside) where
  point := B.point
  admissible := B.admissible
  ordinary_converges := B.ordinary_converges
  flag := B.flag
  flag_saturated := B.flag_saturated
  flag_scale := by
    intro q i
    have band : X.core.firstBand = C.firstBand := by
      apply Fin.ext
      rw [X.core.firstBand_zero, C.firstBand_zero]
    have function : C.logarithm true C.firstBand i = X.core.logarithm true X.core.firstBand i := by
      rw [band, X.logarithm_frame]
    have value := value_eq_on_frame function (congrFun X.realLift_frame.symm (B.point q))
      ((recut C U V context).realLogarithm (B.point q) (B.admissible q) i)
      ((recut X.core U V inside).realLogarithm (B.point q) (B.admissible q) i)
    exact (B.flag_scale q i).trans (congrArg (fun z : ℂ => Real.exp z.re) value)
  flag_background := by
    intro q i
    have band : X.core.firstBand = C.firstBand := by
      apply Fin.ext
      rw [X.core.firstBand_zero, C.firstBand_zero]
    have function : C.background true C.firstBand i = X.core.background true X.core.firstBand i := by
      rw [band, X.background_frame]
    have value := value_eq_on_frame function (congrFun X.realLift_frame.symm (B.point q))
      ((recut C U V context).realBackground (B.point q) (B.admissible q) i)
      ((recut X.core U V inside).realBackground (B.point q) (B.admissible q) i)
    exact (B.flag_background q i).trans (congrArg Complex.re value)

/-- The context's retained regime supplies the regime of every recut member. -/
theorem jointLaw_recut_of_context_regime (j : Fin n) {U : Set (Space n)} {V : Set (Space k)}
    (context : Inside C U V) (inside : ∀ e, Inside (Y e).core U V)
    (B : PacketRegimeWitness (recut C U V context)) (old : JointLaw C Y) :
    JointLaw (recut C U V context) (fun e => recutAtom (Y e) context (inside e)) :=
  jointLaw_recut j context inside ⟨_, (B.admissible 0).2⟩
    (fun e => frame_recut_regime (Y e) context (inside e) B) old

end Hilbert16.CleanRoom.JointGrowth
