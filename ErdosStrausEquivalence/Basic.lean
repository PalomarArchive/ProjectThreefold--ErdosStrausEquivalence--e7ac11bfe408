module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The Bloom–Elsholtz congruence criterion for the Erdős–Straus conjecture

Theorem 1 of T. F. Bloom and C. Elsholtz, *Egyptian fractions*, Nieuw Archief voor Wiskunde
5/23 (2022), no. 4, 237–245 (arXiv:2210.04496): the Erdős–Straus conjecture is equivalent to
the statement that every prime `p` lies in one of the congruence classes

* `p ≡ -a/c (mod 4acd - 1)` for some `a, c, d ≥ 1`, or
* `p ≡ -(4c²d + 1)/k (mod 4cd)` for some `c, d, k ≥ 1` with `k ∣ 4c²d + 1`.

Since `4acd - 1 ≡ -1 (mod c)`, `c` is invertible modulo `4acd - 1`, so the first congruence
says exactly `4acd - 1 ∣ cp + a`. In the second, `(4c²d + 1)/k` is an integer and the
congruence says `4cd ∣ p + (4c²d + 1)/k`.

Main results:
* `hasRep_iff_inFamilies`: for a prime `p`, `4/p = 1/x + 1/y + 1/z` has a solution in
  positive integers if and only if `p` lies in one of the two families.
* `erdos_straus_iff_families`: Theorem 1 of Bloom–Elsholtz (positive `x, y, z`, all `n ≥ 2`).
* `erdos_242_iff_families`: the same criterion for the Formal Conjectures statement of
  Erdős Problem 242 (distinct `1 ≤ x < y < z`, all `n > 2`).
-/

namespace ErdosStrausEquivalence

/-- `4/n = 1/x + 1/y + 1/z` with positive integers `x, y, z`. -/
def HasRep (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

/-- `4/n = 1/x + 1/y + 1/z` with `1 ≤ x < y < z`. -/
def HasRepD (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

/-- The first family: `p ≡ -a/c (mod 4acd - 1)`, i.e. `4acd - 1 ∣ cp + a`. -/
def FamilyOne (p : ℕ) : Prop :=
  ∃ a c d : ℕ, 0 < a ∧ 0 < c ∧ 0 < d ∧ 4 * a * c * d - 1 ∣ c * p + a

/-- The second family: `p ≡ -(4c²d + 1)/k (mod 4cd)` for some `k ∣ 4c²d + 1`. -/
def FamilyTwo (p : ℕ) : Prop :=
  ∃ c d k : ℕ, 0 < c ∧ 0 < d ∧ 0 < k ∧ k ∣ 4 * c ^ 2 * d + 1 ∧
    4 * c * d ∣ p + (4 * c ^ 2 * d + 1) / k

/-- `p` lies in at least one of the two families. -/
def InFamilies (p : ℕ) : Prop := FamilyOne p ∨ FamilyTwo p

/-! ### Clearing denominators -/

theorem eq_iff_nat {n x y z : ℕ} (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (4 : ℚ) / n = 1 / x + 1 / y + 1 / z ↔ 4 * x * y * z = n * (y * z + x * z + x * y) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  have hz' : (z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  rw [div_add_div _ _ hx' hy', div_add_div _ _ (mul_ne_zero hx' hy') hz',
    div_eq_div_iff hn' (mul_ne_zero (mul_ne_zero hx' hy') hz')]
  constructor
  · intro h
    have h' : ((4 * x * y * z : ℕ) : ℚ) = ((n * (y * z + x * z + x * y) : ℕ) : ℚ) := by
      push_cast
      linear_combination h
    exact_mod_cast h'
  · intro h
    have h' : ((4 * x * y * z : ℕ) : ℚ) = ((n * (y * z + x * z + x * y) : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at h'
    linear_combination h'

/-! ### Each family gives a representation -/

/-- If `cp + a = b (4acd - 1)` then `4/p = 1/(abd) + 1/(acdp) + 1/(bcdp)`. -/
theorem hasRep_of_familyOne {p : ℕ} (hp : 0 < p) (h : FamilyOne p) : HasRep p := by
  obtain ⟨a, c, d, ha, hc, hd, b, hb⟩ := h
  have hM : 1 ≤ 4 * a * c * d := by
    have : 0 < 4 * a * c * d := by positivity
    omega
  have key : c * p + a + b = 4 * a * c * d * b := by
    have e : (4 * a * c * d - 1) * b + b = 4 * a * c * d * b := by
      calc (4 * a * c * d - 1) * b + b = (4 * a * c * d - 1 + 1) * b := by ring
        _ = 4 * a * c * d * b := by rw [Nat.sub_add_cancel hM]
    omega
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0, mul_zero] at hb
      omega
    · exact h0
  refine ⟨a * b * d, a * c * d * p, b * c * d * p, by positivity, by positivity,
    by positivity, ?_⟩
  rw [eq_iff_nat hp (by positivity) (by positivity) (by positivity)]
  calc 4 * (a * b * d) * (a * c * d * p) * (b * c * d * p)
      = a * b * c * d ^ 2 * p ^ 2 * (4 * a * c * d * b) := by ring
    _ = a * b * c * d ^ 2 * p ^ 2 * (c * p + a + b) := by rw [← key]
    _ = p * ((a * c * d * p) * (b * c * d * p) + (a * b * d) * (b * c * d * p)
          + (a * b * d) * (a * c * d * p)) := by ring

/-- If `km = 4c²d + 1` and `p + m = 4acd`, then with `f = ak - c`,
`4/p = 1/(adf) + 1/(acd) + 1/(fcdp)`. -/
theorem hasRep_of_familyTwo {p : ℕ} (hp : 0 < p) (h : FamilyTwo p) : HasRep p := by
  obtain ⟨c, d, k, hc, hd, hk, ⟨m, hm⟩, a, ha⟩ := h
  have hdiv : (4 * c ^ 2 * d + 1) / k = m := by
    rw [hm]
    exact Nat.mul_div_cancel_left m hk
  rw [hdiv] at ha
  have h1 : k * p + 4 * c ^ 2 * d + 1 = 4 * c * d * a * k := by
    calc k * p + 4 * c ^ 2 * d + 1 = k * p + (4 * c ^ 2 * d + 1) := by ring
      _ = k * p + k * m := by rw [hm]
      _ = k * (p + m) := by ring
      _ = k * (4 * c * d * a) := by rw [ha]
      _ = 4 * c * d * a * k := by ring
  have hak : c < a * k := by
    by_contra hcon
    push_neg at hcon
    have h2 : 4 * c * d * a * k ≤ 4 * c ^ 2 * d := by
      calc 4 * c * d * a * k = 4 * c * d * (a * k) := by ring
        _ ≤ 4 * c * d * c := Nat.mul_le_mul_left _ hcon
        _ = 4 * c ^ 2 * d := by ring
    omega
  obtain ⟨f, hf⟩ : ∃ f : ℕ, a * k = c + f := ⟨a * k - c, by omega⟩
  have hf0 : 0 < f := by omega
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0, zero_mul] at hak
      omega
    · exact h0
  have key : k * p + 1 = 4 * c * d * f := by
    have e1 : 4 * c * d * a * k = 4 * c ^ 2 * d + 4 * c * d * f := by
      calc 4 * c * d * a * k = 4 * c * d * (a * k) := by ring
        _ = 4 * c * d * (c + f) := by rw [hf]
        _ = 4 * c ^ 2 * d + 4 * c * d * f := by ring
    omega
  refine ⟨a * d * f, a * c * d, f * c * d * p, by positivity, by positivity,
    by positivity, ?_⟩
  rw [eq_iff_nat hp (by positivity) (by positivity) (by positivity)]
  calc 4 * (a * d * f) * (a * c * d) * (f * c * d * p)
      = a * c * d ^ 2 * f * p * (a * (4 * c * d * f)) := by ring
    _ = a * c * d ^ 2 * f * p * (a * (k * p + 1)) := by rw [← key]
    _ = a * c * d ^ 2 * f * p * ((a * k) * p + a) := by ring
    _ = a * c * d ^ 2 * f * p * ((c + f) * p + a) := by rw [hf]
    _ = p * ((a * c * d) * (f * c * d * p) + (a * d * f) * (f * c * d * p)
          + (a * d * f) * (a * c * d)) := by ring

/-! ### Every representation of a prime comes from one of the families -/

/-- Type II: `p ∤ x` and `4xYZ = pYZ + x(Y + Z)` (from `y = pY`, `z = pZ`). -/
theorem familyOne_of_typeII {p x Y Z : ℕ} (hp : p.Prime) (hx : 0 < x) (hY : 0 < Y)
    (hZ : 0 < Z) (hpx : ¬ p ∣ x) (h : 4 * x * Y * Z = p * Y * Z + x * (Y + Z)) :
    FamilyOne p := by
  -- write `Y = g u`, `Z = g v` with `u, v` coprime
  obtain ⟨g, u, v, hg0, hcop, rfl, rfl⟩ :
      ∃ g u v : ℕ, 0 < g ∧ Nat.Coprime u v ∧ Y = g * u ∧ Z = g * v := by
    have hg : 0 < Nat.gcd Y Z := Nat.gcd_pos_of_pos_left Z hY
    exact ⟨Nat.gcd Y Z, Y / Nat.gcd Y Z, Z / Nat.gcd Y Z, hg, Nat.coprime_div_gcd_div_gcd hg,
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left Y Z)).symm,
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right Y Z)).symm⟩
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hY)
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; simp at hZ)
  -- divide by `g`
  have h3 : 4 * x * g * u * v = p * g * u * v + x * (u + v) := by
    apply Nat.eq_of_mul_eq_mul_left hg0
    calc g * (4 * x * g * u * v) = 4 * x * (g * u) * (g * v) := by ring
      _ = p * (g * u) * (g * v) + x * (g * u + g * v) := h
      _ = g * (p * g * u * v + x * (u + v)) := by ring
  -- `uv ∣ x`
  have hcop2 : Nat.Coprime (u * v) (u + v) :=
    Nat.Coprime.mul_left (by simpa using hcop) (by simpa using hcop.symm)
  have h4 : u * v ∣ x * (u + v) := by
    have hm : u * v ∣ p * g * u * v := ⟨p * g, by ring⟩
    have hsum : u * v ∣ p * g * u * v + x * (u + v) := by
      rw [← h3]
      exact ⟨4 * x * g, by ring⟩
    exact (Nat.dvd_add_right hm).mp hsum
  obtain ⟨w, rfl⟩ := hcop2.dvd_of_dvd_mul_right h4
  have hw0 : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
  -- divide by `uv`
  have h5 : 4 * u * v * w * g = p * g + w * (u + v) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hu0 hv0)
    calc u * v * (4 * u * v * w * g) = 4 * (u * v * w) * g * u * v := by ring
      _ = p * g * u * v + u * v * w * (u + v) := h3
      _ = u * v * (p * g + w * (u + v)) := by ring
  -- `w ∣ g`
  have hpw : ¬ p ∣ w := fun h' => hpx (h'.mul_left (u * v))
  have h6 : w ∣ p * g := by
    have hm : w ∣ w * (u + v) := ⟨u + v, rfl⟩
    have hsum : w ∣ w * (u + v) + p * g := by
      rw [add_comm (w * (u + v)) (p * g), ← h5]
      exact ⟨4 * u * v * g, by ring⟩
    exact (Nat.dvd_add_right hm).mp hsum
  have hcopw : Nat.Coprime w p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpw).symm
  obtain ⟨t, rfl⟩ := hcopw.dvd_of_dvd_mul_left h6
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hg0)
  -- divide by `w`
  have h8 : 4 * u * v * w * t = p * t + (u + v) := by
    apply Nat.eq_of_mul_eq_mul_left hw0
    calc w * (4 * u * v * w * t) = 4 * u * v * w * (w * t) := by ring
      _ = p * (w * t) + w * (u + v) := h5
      _ = w * (p * t + (u + v)) := by ring
  -- `a = u`, `b = v`, `c = t`, `d = w`: `tp + u = v (4utw - 1)`
  refine ⟨u, t, w, hu0, ht0, hw0, v, ?_⟩
  have hM : 1 ≤ 4 * u * t * w := by
    have : 0 < 4 * u * t * w := by positivity
    omega
  have e1 : (4 * u * t * w - 1) * v + v = 4 * u * t * w * v := by
    calc (4 * u * t * w - 1) * v + v = (4 * u * t * w - 1 + 1) * v := by ring
      _ = 4 * u * t * w * v := by rw [Nat.sub_add_cancel hM]
  have e2 : 4 * u * t * w * v = 4 * u * v * w * t := by ring
  have e3 : t * p = p * t := Nat.mul_comm t p
  omega

/-- Type I: `p ∤ x`, `p ∤ y` and `4xyZ = pZ(x + y) + xy` (from `z = pZ`). -/
theorem familyTwo_of_typeI {p x y Z : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y)
    (hZ : 0 < Z) (hpx : ¬ p ∣ x) (hpy : ¬ p ∣ y)
    (h : 4 * x * y * Z = p * Z * (x + y) + x * y) : FamilyTwo p := by
  -- write `x = g X`, `y = g Y` with `X, Y` coprime
  obtain ⟨g, X, Y, hg0, hcop, rfl, rfl⟩ :
      ∃ g X Y : ℕ, 0 < g ∧ Nat.Coprime X Y ∧ x = g * X ∧ y = g * Y := by
    have hg : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left y hx
    exact ⟨Nat.gcd x y, x / Nat.gcd x y, y / Nat.gcd x y, hg, Nat.coprime_div_gcd_div_gcd hg,
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)).symm,
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)).symm⟩
  have hX0 : 0 < X := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
  have hY0 : 0 < Y := Nat.pos_of_ne_zero (by rintro rfl; simp at hy)
  have hpX : ¬ p ∣ X := fun h' => hpx (h'.mul_left g)
  have hpY : ¬ p ∣ Y := fun h' => hpy (h'.mul_left g)
  -- divide by `g`
  have h2 : 4 * g * X * Y * Z = p * Z * (X + Y) + g * X * Y := by
    apply Nat.eq_of_mul_eq_mul_left hg0
    calc g * (4 * g * X * Y * Z) = 4 * (g * X) * (g * Y) * Z := by ring
      _ = p * Z * (g * X + g * Y) + g * X * (g * Y) := h
      _ = g * (p * Z * (X + Y) + g * X * Y) := by ring
  -- `XY ∣ Z`
  have h3 : X * Y ∣ Z * (p * (X + Y)) := by
    have hm : X * Y ∣ g * X * Y := ⟨g, by ring⟩
    have hsum : X * Y ∣ g * X * Y + Z * (p * (X + Y)) := by
      have e : g * X * Y + Z * (p * (X + Y)) = 4 * g * X * Y * Z := by
        rw [h2]
        ring
      rw [e]
      exact ⟨4 * g * Z, by ring⟩
    exact (Nat.dvd_add_right hm).mp hsum
  have hcopXp : Nat.Coprime (X * Y) p :=
    (Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpX)
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpY)).symm
  have hcopXY : Nat.Coprime (X * Y) (X + Y) :=
    Nat.Coprime.mul_left (by simpa using hcop) (by simpa using hcop.symm)
  obtain ⟨e, rfl⟩ := (Nat.Coprime.mul_right hcopXp hcopXY).dvd_of_dvd_mul_right h3
  have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hZ)
  -- divide by `XY`
  have h5 : 4 * g * X * Y * e = p * e * (X + Y) + g := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hX0 hY0)
    calc X * Y * (4 * g * X * Y * e) = 4 * g * X * Y * (X * Y * e) := by ring
      _ = p * (X * Y * e) * (X + Y) + g * X * Y := h2
      _ = X * Y * (p * e * (X + Y) + g) := by ring
  -- `e ∣ g`
  have h6 : e ∣ g := by
    have hm : e ∣ p * e * (X + Y) := ⟨p * (X + Y), by ring⟩
    have hsum : e ∣ p * e * (X + Y) + g := by
      rw [← h5]
      exact ⟨4 * g * X * Y, by ring⟩
    exact (Nat.dvd_add_right hm).mp hsum
  obtain ⟨f, rfl⟩ := h6
  have hf0 : 0 < f := Nat.pos_of_ne_zero (by rintro rfl; simp at hg0)
  -- divide by `e`: `4 f X Y e = p (X + Y) + f`
  have h7 : 4 * f * X * Y * e = p * (X + Y) + f := by
    apply Nat.eq_of_mul_eq_mul_left he0
    calc e * (4 * f * X * Y * e) = 4 * (e * f) * X * Y * e := by ring
      _ = p * e * (X + Y) + e * f := h5
      _ = e * (p * (X + Y) + f) := by ring
  -- `f ∣ X + Y`
  have hpf : ¬ p ∣ f := fun h' => hpx ((h'.mul_left e).mul_right X)
  have h8 : f ∣ p * (X + Y) := by
    have hm : f ∣ f := dvd_refl f
    have hsum : f ∣ f + p * (X + Y) := by
      have e' : f + p * (X + Y) = 4 * f * X * Y * e := by
        rw [h7]
        ring
      rw [e']
      exact ⟨4 * X * Y * e, by ring⟩
    exact (Nat.dvd_add_right hm).mp hsum
  have hcopf : Nat.Coprime f p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpf).symm
  obtain ⟨kk, hkk⟩ := hcopf.dvd_of_dvd_mul_left h8
  have hkk0 : 0 < kk := Nat.pos_of_ne_zero (by rintro rfl; omega)
  -- divide by `f`: `4 X Y e = p kk + 1`
  have h9 : 4 * X * Y * e = p * kk + 1 := by
    apply Nat.eq_of_mul_eq_mul_left hf0
    calc f * (4 * X * Y * e) = 4 * f * X * Y * e := by ring
      _ = p * (X + Y) + f := h7
      _ = p * (f * kk) + f := by rw [hkk]
      _ = f * (p * kk + 1) := by ring
  -- `4 Y² e + 1 = kk (4 f Y e - p)`
  have h10 : p * kk + 4 * Y ^ 2 * e + 1 = 4 * f * Y * e * kk := by
    have e1 : 4 * Y * e * (X + Y) = 4 * f * Y * e * kk := by
      rw [hkk]
      ring
    have e2 : 4 * Y * e * (X + Y) = 4 * X * Y * e + 4 * Y ^ 2 * e := by ring
    omega
  have hgt : p < 4 * f * Y * e := by
    by_contra hcon
    push_neg at hcon
    have : 4 * f * Y * e * kk ≤ p * kk := Nat.mul_le_mul_right kk hcon
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 4 * f * Y * e = p + m := ⟨4 * f * Y * e - p, by omega⟩
  have hfac : 4 * Y ^ 2 * e + 1 = kk * m := by
    have e3 : 4 * f * Y * e * kk = p * kk + kk * m := by
      rw [hm]
      ring
    omega
  -- `c = Y`, `d = e`, `k = kk`
  refine ⟨Y, e, kk, hY0, he0, hkk0, ⟨m, hfac⟩, f, ?_⟩
  rw [hfac, Nat.mul_div_cancel_left m hkk0, ← hm]
  ring

theorem familyOne_of_two {p x y z : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hpx : ¬ p ∣ x) (hpy : p ∣ y) (hpz : p ∣ z)
    (h : 4 * x * y * z = p * (y * z + x * z + x * y)) : FamilyOne p := by
  obtain ⟨Y, rfl⟩ := hpy
  obtain ⟨Z, rfl⟩ := hpz
  have hp0 := hp.pos
  have hY : 0 < Y := Nat.pos_of_ne_zero (by rintro rfl; simp at hy)
  have hZ : 0 < Z := Nat.pos_of_ne_zero (by rintro rfl; simp at hz)
  refine familyOne_of_typeII hp hx hY hZ hpx ?_
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp0 hp0)
  calc p * p * (4 * x * Y * Z) = 4 * x * (p * Y) * (p * Z) := by ring
    _ = p * ((p * Y) * (p * Z) + x * (p * Z) + x * (p * Y)) := h
    _ = p * p * (p * Y * Z + x * (Y + Z)) := by ring

theorem familyTwo_of_one {p x y z : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hpx : ¬ p ∣ x) (hpy : ¬ p ∣ y) (hpz : p ∣ z)
    (h : 4 * x * y * z = p * (y * z + x * z + x * y)) : FamilyTwo p := by
  obtain ⟨Z, rfl⟩ := hpz
  have hp0 := hp.pos
  have hZ : 0 < Z := Nat.pos_of_ne_zero (by rintro rfl; simp at hz)
  refine familyTwo_of_typeI hp hx hy hZ hpx hpy ?_
  apply Nat.eq_of_mul_eq_mul_left hp0
  calc p * (4 * x * y * Z) = 4 * x * y * (p * Z) := by ring
    _ = p * (y * (p * Z) + x * (p * Z) + x * y) := h
    _ = p * (p * Z * (x + y) + x * y) := by ring

theorem not_all_three {p x y z : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hpx : p ∣ x) (hpy : p ∣ y) (hpz : p ∣ z)
    (h : 4 * x * y * z = p * (y * z + x * z + x * y)) : False := by
  obtain ⟨X, rfl⟩ := hpx
  obtain ⟨Y, rfl⟩ := hpy
  obtain ⟨Z, rfl⟩ := hpz
  have hp0 := hp.pos
  have hX : 0 < X := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
  have hY : 0 < Y := Nat.pos_of_ne_zero (by rintro rfl; simp at hy)
  have hZ : 0 < Z := Nat.pos_of_ne_zero (by rintro rfl; simp at hz)
  have hX1 : 1 ≤ X := hX
  have hY1 : 1 ≤ Y := hY
  have hZ1 : 1 ≤ Z := hZ
  have e : 4 * X * Y * Z = Y * Z + X * Z + X * Y := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos hp0 hp0) hp0)
    calc p * p * p * (4 * X * Y * Z) = 4 * (p * X) * (p * Y) * (p * Z) := by ring
      _ = p * ((p * Y) * (p * Z) + (p * X) * (p * Z) + (p * X) * (p * Y)) := h
      _ = p * p * p * (Y * Z + X * Z + X * Y) := by ring
  have h1 : Y * Z ≤ X * Y * Z := by
    calc Y * Z = 1 * (Y * Z) := by ring
      _ ≤ X * (Y * Z) := Nat.mul_le_mul_right _ hX1
      _ = X * Y * Z := by ring
  have h2 : X * Z ≤ X * Y * Z := by
    calc X * Z = 1 * (X * Z) := by ring
      _ ≤ Y * (X * Z) := Nat.mul_le_mul_right _ hY1
      _ = X * Y * Z := by ring
  have h3 : X * Y ≤ X * Y * Z := by
    calc X * Y = X * Y * 1 := by ring
      _ ≤ X * Y * Z := Nat.mul_le_mul_left _ hZ1
  have h4 : 0 < X * Y * Z := by positivity
  have h5 : 4 * X * Y * Z = 4 * (X * Y * Z) := by ring
  omega

theorem not_none {p x y z : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpx : ¬ p ∣ x)
    (hpy : ¬ p ∣ y) (hpz : ¬ p ∣ z) (h : 4 * x * y * z = p * (y * z + x * z + x * y)) :
    False := by
  have hdvd : p ∣ 4 * x * y * z := ⟨_, h⟩
  rcases hp.dvd_mul.mp hdvd with h1 | h1
  · rcases hp.dvd_mul.mp h1 with h2 | h2
    · rcases hp.dvd_mul.mp h2 with h3 | h3
      · have h4 : p ∣ 2 * 2 := by simpa using h3
        have h5 : p ∣ 2 := by
          rcases hp.dvd_mul.mp h4 with h6 | h6 <;> exact h6
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h5)
      · exact hpx h3
    · exact hpy h2
  · exact hpz h1

/-- Every representation of a prime `p` puts `p` in one of the two families. -/
theorem inFamilies_of_hasRep {p : ℕ} (hp : p.Prime) (h : HasRep p) : InFamilies p := by
  obtain ⟨x, y, z, hx, hy, hz, hxyz⟩ := h
  rw [eq_iff_nat hp.pos hx hy hz] at hxyz
  by_cases hp2 : p = 2
  · subst hp2
    exact Or.inl ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  by_cases hpx : p ∣ x <;> by_cases hpy : p ∣ y <;> by_cases hpz : p ∣ z
  · exact (not_all_three hp hx hy hz hpx hpy hpz hxyz).elim
  · refine Or.inl (familyOne_of_two hp hz hx hy hpz hpx hpy ?_)
    calc 4 * z * x * y = 4 * x * y * z := by ring
      _ = p * (y * z + x * z + x * y) := hxyz
      _ = p * (x * y + z * y + z * x) := by ring
  · refine Or.inl (familyOne_of_two hp hy hx hz hpy hpx hpz ?_)
    calc 4 * y * x * z = 4 * x * y * z := by ring
      _ = p * (y * z + x * z + x * y) := hxyz
      _ = p * (x * z + y * z + y * x) := by ring
  · refine Or.inr (familyTwo_of_one hp hy hz hx hpy hpz hpx ?_)
    calc 4 * y * z * x = 4 * x * y * z := by ring
      _ = p * (y * z + x * z + x * y) := hxyz
      _ = p * (z * x + y * x + y * z) := by ring
  · exact Or.inl (familyOne_of_two hp hx hy hz hpx hpy hpz hxyz)
  · refine Or.inr (familyTwo_of_one hp hx hz hy hpx hpz hpy ?_)
    calc 4 * x * z * y = 4 * x * y * z := by ring
      _ = p * (y * z + x * z + x * y) := hxyz
      _ = p * (z * y + x * y + x * z) := by ring
  · exact Or.inr (familyTwo_of_one hp hx hy hz hpx hpy hpz hxyz)
  · exact (not_none hp hp2 hpx hpy hpz hxyz).elim

/-! ### The criterion -/

/-- For a prime `p`: `4/p` is a sum of three unit fractions iff `p` lies in one of the
two families. -/
theorem hasRep_iff_inFamilies {p : ℕ} (hp : p.Prime) : HasRep p ↔ InFamilies p := by
  refine ⟨inFamilies_of_hasRep hp, ?_⟩
  rintro (h | h)
  · exact hasRep_of_familyOne hp.pos h
  · exact hasRep_of_familyTwo hp.pos h

theorem hasRep_mul {n m : ℕ} (h : HasRep n) (hm : 0 < m) : HasRep (n * m) := by
  obtain ⟨x, y, z, hx, hy, hz, hxyz⟩ := h
  refine ⟨x * m, y * m, z * m, Nat.mul_pos hx hm, Nat.mul_pos hy hm, Nat.mul_pos hz hm, ?_⟩
  push_cast
  rw [← div_div, hxyz, add_div, add_div, div_div, div_div, div_div]

/-- **Bloom–Elsholtz, Theorem 1.** The Erdős–Straus conjecture holds iff every prime lies
in one of the two families. -/
theorem erdos_straus_iff_families :
    (∀ n : ℕ, 2 ≤ n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / n = 1 / x + 1 / y + 1 / z) ↔ ∀ p : ℕ, p.Prime → InFamilies p := by
  constructor
  · intro h p hp
    exact inFamilies_of_hasRep hp (h p hp.two_le)
  · intro h n hn
    obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    exact hasRep_mul ((hasRep_iff_inFamilies hp).mpr (h p hp)) hm

/-! ### Distinct denominators (the Formal Conjectures statement of Erdős Problem 242) -/

theorem splitD {n a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : 2 ≤ b)
    (h : (4 : ℚ) / n = 1 / a + 1 / b) : HasRepD n := by
  refine ⟨a, b + 1, b * (b + 1), ha, by omega, by nlinarith, ?_⟩
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hb1 : (b : ℚ) + 1 ≠ 0 := by positivity
  have key : (1 : ℚ) / b = 1 / (b + 1) + 1 / (b * (b + 1)) := by
    rw [div_add_div _ _ hb1 (mul_ne_zero hb' hb1),
      div_eq_div_iff hb' (mul_ne_zero hb1 (mul_ne_zero hb' hb1))]
    ring
  push_cast
  rw [h, key]
  ring

theorem scaleD {m k : ℕ} (hk : 0 < k) (h : HasRepD m) : HasRepD (m * k) := by
  obtain ⟨x, y, z, hx, hxy, hyz, hxyz⟩ := h
  refine ⟨x * k, y * k, z * k, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  push_cast
  rw [← div_div, hxyz, add_div, add_div, div_div, div_div, div_div]

theorem hasRepD_four : HasRepD 4 :=
  ⟨2, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem hasRepD_of_distinct {n x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : (4 : ℚ) / n = 1 / x + 1 / y + 1 / z) : HasRepD n := by
  have hx1 : 1 ≤ x := hx
  have hy1 : 1 ≤ y := hy
  have hz1 : 1 ≤ z := hz
  rcases Nat.lt_or_gt_of_ne hxy with h1 | h1 <;>
  rcases Nat.lt_or_gt_of_ne hxz with h2 | h2 <;>
  rcases Nat.lt_or_gt_of_ne hyz with h3 | h3
  · exact ⟨x, y, z, hx1, h1, h3, h⟩
  · exact ⟨x, z, y, hx1, h2, h3, by rw [h]; ring⟩
  · exfalso
    omega
  · exact ⟨z, x, y, hz1, h2, h1, by rw [h]; ring⟩
  · exact ⟨y, x, z, hy1, h1, h2, by rw [h]; ring⟩
  · exfalso
    omega
  · exact ⟨y, z, x, hy1, h3, h2, by rw [h]; ring⟩
  · exact ⟨z, y, x, hz1, h3, h1, by rw [h]; ring⟩

/-- For odd `n`, a repeated denominator `r` in `4/n = 2/r + 1/z` is even, so the
representation can be split into one with distinct denominators. -/
theorem hasRepD_of_two_equal {n r z : ℕ} (hodd : Odd n) (hn3 : 3 ≤ n) (hr : 0 < r)
    (hz : 0 < z) (h : (4 : ℚ) / n = 2 / r + 1 / z) : HasRepD n := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have hz' : (z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  have hnat : 4 * r * z = n * (2 * z + r) := by
    have h0 := h
    rw [div_add_div _ _ hr' hz', div_eq_div_iff hn' (mul_ne_zero hr' hz')] at h0
    have h' : ((4 * r * z : ℕ) : ℚ) = ((n * (2 * z + r) : ℕ) : ℚ) := by
      push_cast
      linear_combination h0
    exact_mod_cast h'
  have hEven : Even r := by
    have h1 : Even (n * (2 * z + r)) := by
      rw [← hnat]
      exact ⟨2 * r * z, by ring⟩
    rcases Nat.even_mul.mp h1 with h2 | h2
    · exact absurd h2 (Nat.not_even_iff_odd.mpr hodd)
    · exact (Nat.even_add.mp h2).mp (even_two_mul z)
  obtain ⟨s, rfl⟩ := hEven
  have hs : 0 < s := by omega
  have hs1 : 1 ≤ s := hs
  have hz1 : 1 ≤ z := hz
  have hs' : (s : ℚ) ≠ 0 := by exact_mod_cast hs.ne'
  have e : (2 : ℚ) / ((s + s : ℕ) : ℚ) = 1 / s := by
    have hss : ((s : ℚ) + s) ≠ 0 := by positivity
    push_cast
    rw [div_eq_div_iff hss hs']
    ring
  have h2 : (4 : ℚ) / n = 1 / s + 1 / z := by rw [h, e]
  rcases le_total s z with hsz | hzs
  · have hz2 : 2 ≤ z := by
      by_contra hcon
      have hz1' : z = 1 := by omega
      have hs1' : s = 1 := by omega
      subst hz1' hs1'
      omega
    exact splitD hs1 hsz hz2 h2
  · have hs2 : 2 ≤ s := by
      by_contra hcon
      have hs1' : s = 1 := by omega
      have hz1' : z = 1 := by omega
      subst hz1' hs1'
      omega
    exact splitD hz1 hzs hs2 (by rw [h2]; ring)

/-- For odd `n ≥ 3`, any representation of `4/n` can be made one with distinct
denominators. -/
theorem hasRepD_of_hasRep_odd {n : ℕ} (hodd : Odd n) (hn3 : 3 ≤ n) (h : HasRep n) :
    HasRepD n := by
  obtain ⟨x, y, z, hx, hy, hz, hxyz⟩ := h
  by_cases hxy : x = y
  · by_cases hxz : x = z
    · exfalso
      rw [← hxy, ← hxz] at hxyz
      rw [eq_iff_nat (by omega) hx hx hx] at hxyz
      have e : 4 * x = 3 * n := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hx hx)
        calc x * x * (4 * x) = 4 * x * x * x := by ring
          _ = n * (x * x + x * x + x * x) := hxyz
          _ = x * x * (3 * n) := by ring
      obtain ⟨k, hk⟩ := hodd
      omega
    · exact hasRepD_of_two_equal hodd hn3 hx hz (by rw [hxyz, ← hxy]; ring)
  · by_cases hxz : x = z
    · exact hasRepD_of_two_equal hodd hn3 hx hy (by rw [hxyz, ← hxz]; ring)
    · by_cases hyz : y = z
      · exact hasRepD_of_two_equal hodd hn3 hy hx (by rw [hxyz, ← hyz]; ring)
      · exact hasRepD_of_distinct hx hy hz hxy hxz hyz hxyz

/-- Every `n > 2` is divisible by `4` or by an odd prime. -/
theorem four_dvd_or_odd_prime_dvd (n : ℕ) (hn : 2 < n) :
    4 ∣ n ∨ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ n := by
  by_cases h4 : 4 ∣ n
  · exact Or.inl h4
  right
  -- an odd divisor `m ≠ 1` of `n` (`n` itself, or `n / 2`)
  obtain ⟨m, hm, hmodd, hm1⟩ : ∃ m : ℕ, m ∣ n ∧ m % 2 = 1 ∧ m ≠ 1 := by
    by_cases h2 : n % 2 = 1
    · exact ⟨n, dvd_refl n, h2, by omega⟩
    · exact ⟨n / 2, Nat.div_dvd_of_dvd (by omega), by omega, by omega⟩
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
  refine ⟨p, hp, ?_, hpm.trans hm⟩
  rintro rfl
  omega

theorem hasRepD_of_families (hfam : ∀ p : ℕ, p.Prime → InFamilies p) (n : ℕ) (hn : 2 < n) :
    HasRepD n := by
  rcases four_dvd_or_odd_prime_dvd n hn with ⟨k, rfl⟩ | ⟨p, hp, hp2, k, rfl⟩
  · have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    exact scaleD hk hasRepD_four
  · have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have hpodd : Odd p := hp.eq_two_or_odd'.resolve_left hp2
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    exact scaleD hk
      (hasRepD_of_hasRep_odd hpodd hp3 ((hasRep_iff_inFamilies hp).mpr (hfam p hp)))

/-- The criterion for the Formal Conjectures statement of Erdős Problem 242
(`Erdos242.erdos_242`): distinct denominators `1 ≤ x < y < z`, all `n > 2`. -/
theorem erdos_242_iff_families :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔ ∀ p : ℕ, p.Prime → InFamilies p := by
  constructor
  · intro h p hp
    by_cases hp2 : p = 2
    · subst hp2
      exact Or.inl ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · obtain ⟨x, y, z, hx, hxy, hyz, hxyz⟩ := h p (by have := hp.two_le; omega)
      exact inFamilies_of_hasRep hp ⟨x, y, z, by omega, by omega, by omega, hxyz⟩
  · exact hasRepD_of_families

/-! ### The criteria with the families written out -/

/-- `hasRep_iff_inFamilies` with `HasRep` and `InFamilies` unfolded. -/
theorem hasRep_iff_inFamilies_explicit {p : ℕ} (hp : p.Prime) :
    (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / p = 1 / x + 1 / y + 1 / z) ↔
      (∃ a c d : ℕ, 0 < a ∧ 0 < c ∧ 0 < d ∧ 4 * a * c * d - 1 ∣ c * p + a) ∨
      (∃ c d k : ℕ, 0 < c ∧ 0 < d ∧ 0 < k ∧ k ∣ 4 * c ^ 2 * d + 1 ∧
        4 * c * d ∣ p + (4 * c ^ 2 * d + 1) / k) :=
  hasRep_iff_inFamilies hp

/-- `erdos_straus_iff_families` with `InFamilies` unfolded. -/
theorem erdos_straus_iff_families_explicit :
    (∀ n : ℕ, 2 ≤ n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / n = 1 / x + 1 / y + 1 / z) ↔
      ∀ p : ℕ, p.Prime →
        (∃ a c d : ℕ, 0 < a ∧ 0 < c ∧ 0 < d ∧ 4 * a * c * d - 1 ∣ c * p + a) ∨
        (∃ c d k : ℕ, 0 < c ∧ 0 < d ∧ 0 < k ∧ k ∣ 4 * c ^ 2 * d + 1 ∧
          4 * c * d ∣ p + (4 * c ^ 2 * d + 1) / k) :=
  erdos_straus_iff_families

/-- `erdos_242_iff_families` with `InFamilies` unfolded: the statement proposed for Formal
Conjectures as `erdos_242.variants.bloom_elsholtz`. -/
theorem erdos_242_iff_families_explicit :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      ∀ p : ℕ, p.Prime →
        (∃ a c d : ℕ, 0 < a ∧ 0 < c ∧ 0 < d ∧ 4 * a * c * d - 1 ∣ c * p + a) ∨
        (∃ c d k : ℕ, 0 < c ∧ 0 < d ∧ 0 < k ∧ k ∣ 4 * c ^ 2 * d + 1 ∧
          4 * c * d ∣ p + (4 * c ^ 2 * d + 1) / k) :=
  erdos_242_iff_families

end ErdosStrausEquivalence
