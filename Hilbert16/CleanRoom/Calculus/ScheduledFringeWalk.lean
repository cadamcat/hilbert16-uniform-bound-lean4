import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledFringeVertical
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.RawLogarithms
/-! # From the real anchor through the good contours

The sum of the vertical lengths up to a point is its height.
There is just one change of determination at each intervening join.
Source: `03-separation.tex:315–411,959–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {G : AngularGeometry P} {s : Bool} {q l : Fin m} {u v ε : ℝ}

set_option maxHeartbeats 1200000 in
theorem verticalReal_bound (later : q ≤ l) (past : G.commonStart < u) (accurate : G.error.value u ≤ 1)
    (anchor : ∀ t : Fin m, t.val = 0 → verticalReal G s t l u 0 = P.referenceLog l u)
    (jump : ∀ p t : Fin m, p.val + 1 = t.val → t ≤ q →
      |verticalReal G s t l u ((G.room s p).good u) -
        verticalReal G s p l u ((G.room s p).good u)| ≤ ε)
    (mem : atHeight s u v ∈ (G.room s q).domain) (pos : 0 ≤ v)
    (height : ∀ p : Fin m, p.val + 1 = q.val → (G.room s p).good u ≤ v) :
    |verticalReal G s q l u v - P.referenceLog l u| ≤ P.rate l u * v + q.val * ε := by
  have started (t) : (G.room s t).start < u := by rw [G.common_start]; exact past
  have inc (p t : Fin m) (lt : p < t) : (G.room s p).good u ≤ (G.room s t).good u := by
    linarith [collar_edges_separated G s past lt, (G.room s p).collar_positive _ (started _),
      (G.room s t).collar_positive _ (started _)]
  have claim : ∀ d : ℕ, ∀ t : Fin m, t.val = d → t ≤ q → ∀ y : ℝ,
      atHeight s u y ∈ (G.room s t).domain → 0 ≤ y →
      (∀ p : Fin m, p.val + 1 = t.val → (G.room s p).good u ≤ y) →
      |verticalReal G s t l u y - P.referenceLog l u| ≤ P.rate l u * y + t.val * ε := by
    intro d
    induction d with
    | zero =>
      intro t ht before y hit nonneg _
      have base : atHeight s u 0 ∈ (G.room s t).domain := by
        simpa [atHeight] using G.root_ray t ht s u (started t)
      have le := verticalReal_increment (before.trans later) accurate base hit nonneg
      rw [anchor t ht, sub_zero] at le
      simpa only [ht, Nat.cast_zero, zero_mul, add_zero] using le
    | succ d ih =>
      intro t ht before y hit nonneg high
      let p : Fin m := ⟨d, by omega⟩
      have step : p.val + 1 = t.val := ht.symm
      have lt : p < t := Fin.lt_def.mpr (by omega)
      let a := (G.room s p).good u
      have lower := high p step
      have base : atHeight s u a ∈ (G.room s t).domain := by
        refine (atHeight_mem_band_iff _ _ _).mpr ⟨started _, ?_, lower.trans_lt
          ((atHeight_mem_band_iff _ _ _).mp hit).2.2⟩
        rw [G.entering_boundary s t (by omega) u past,
          show (⟨t.val - 1, by omega⟩ : Fin m) = p from Fin.ext (by simp only; omega)]
        exact sub_lt_self _ ((G.room s p).collar_positive u (started p))
      have old := ih p rfl (lt.le.trans before) a (good_height_mem_band _ (started p))
        ((G.room s p).collar_small _ (started p)).1.le
        (fun k hk => inc k p (Fin.lt_def.mpr (by omega)))
      have change := verticalReal_increment (before.trans later) accurate base hit lower
      refine (abs_sub_le _ (verticalReal G s t l u a) _).trans ((add_le_add change
        ((abs_sub_le _ (verticalReal G s p l u a) _).trans (add_le_add (jump p t step before) old))).trans_eq ?_)
      rw [← step, Nat.cast_add, Nat.cast_one]
      ring
  exact claim q.val q rfl le_rfl v mem pos height

#print axioms verticalReal_bound

end Hilbert16.CleanRoom.Route
