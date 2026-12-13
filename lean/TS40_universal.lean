import Mathlib

/-!
# MATEX TS40: universal formal proof (Harish Thotli, 2026)

Accelerated Collatz segments from 2^a + 1 to 2^b + 1 (a, b ≥ 1) with at most one
valuation different from 2 are exactly 3 → 5 and 17 → 13 → 5.
-/

namespace MATEX.TS40

/-! ## Residues of powers -/

theorem three_pow_mod8 : ∀ h : ℕ, (h % 2 = 0 ∧ 3 ^ h % 8 = 1) ∨ (h % 2 = 1 ∧ 3 ^ h % 8 = 3)
  | 0 => by simp
  | h + 1 => by
    rcases three_pow_mod8 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      refine ⟨by omega, ?_⟩
      rw [pow_succ, Nat.mul_mod, h2]
    · left
      refine ⟨by omega, ?_⟩
      rw [pow_succ, Nat.mul_mod, h2]

theorem two_pow_mod3 : ∀ b : ℕ, 2 ^ b % 3 = 1 ∨ 2 ^ b % 3 = 2
  | 0 => by simp
  | b + 1 => by
    rcases two_pow_mod3 b with h | h
    · right; rw [pow_succ, Nat.mul_mod, h]
    · left; rw [pow_succ, Nat.mul_mod, h]

theorem pow_eq_mul (q k : ℕ) {b : ℕ} (hb : k ≤ b) : q ^ b = q ^ k * q ^ (b - k) := by
  rw [← pow_add]; congr 1; omega

theorem three_pow_ge (h : ℕ) (hh : 2 ≤ h) : 9 ≤ 3 ^ h := by
  calc 9 = 3 ^ 2 := by norm_num
    _ ≤ 3 ^ h := Nat.pow_le_pow_right (by norm_num) hh

theorem three_pow_eq_three {h : ℕ} (e : 3 ^ h = 3) : h = 1 := by
  rcases Nat.lt_or_ge h 2 with hh | hh
  · interval_cases h <;> simp_all
  · have := three_pow_ge h hh; omega

/-! ## The two classical equations (Gersonides, 1342) -/

/-- `3^h + 1 = 2^b` with `h ≥ 1` forces `h = 1`, `b = 2`. -/
theorem gersonides_plus {h b : ℕ} (hh : 1 ≤ h) (e : 3 ^ h + 1 = 2 ^ b) : h = 1 ∧ b = 2 := by
  have hb : b ≤ 2 := by
    by_contra hc
    have h8 : 2 ^ b = 8 * 2 ^ (b - 3) := by
      rw [pow_eq_mul 2 3 (show 3 ≤ b by omega)]; norm_num
    rcases three_pow_mod8 h with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
  have h3 : 3 ≤ 3 ^ h := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  interval_cases b
  · simp at e
  · simp at e; omega
  · refine ⟨three_pow_eq_three (by norm_num at e; omega), rfl⟩

/-- `3^h = 2^c + 1` with `c ≥ 1` forces `(h, c) = (1, 1)` or `(2, 3)`. -/
theorem gersonides_minus {h c : ℕ} (hc : 1 ≤ c) (e : 3 ^ h = 2 ^ c + 1) :
    (h = 1 ∧ c = 1) ∨ (h = 2 ∧ c = 3) := by
  rcases three_pow_mod8 h with ⟨hev, h3⟩ | ⟨hod, h3⟩
  · -- h even: h = 2k and (3^k - 1)(3^k + 1) = 2^c
    obtain ⟨k, hk⟩ : ∃ k, h = 2 * k := ⟨h / 2, by omega⟩
    have hk1 : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
    obtain ⟨d, hd⟩ : ∃ d, 3 ^ k = d + 1 := ⟨3 ^ k - 1, by omega⟩
    have hsq : 3 ^ h = (d + 1) * (d + 1) := by rw [hk, two_mul, pow_add, hd]
    have prod : d * (d + 2) = 2 ^ c := by nlinarith [hsq, e]
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ prod)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ prod)
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · interval_cases i
      · -- d = 1, so 3^k = 2: impossible
        simp at hi
        subst hi
        rcases Nat.eq_zero_or_pos k with hk0 | hk0
        · subst hk0; simp at hd
        · have : 3 ≤ 3 ^ k := by
            calc 3 = 3 ^ 1 := by norm_num
              _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk0
          omega
      · -- d = 2, so 3^k = 3, k = 1, h = 2, 2^c = 8
        simp at hi
        subst hi
        have k1 : k = 1 := three_pow_eq_three (by omega)
        right
        refine ⟨by omega, ?_⟩
        have : (2:ℕ) ^ c = 2 ^ 3 := by norm_num at prod ⊢; omega
        exact Nat.pow_right_injective (le_refl 2) this
    · -- i ≥ 2: d ≡ 0 (mod 4), d + 2 ≡ 2 (mod 4) is a power of two, so d + 2 = 2
      have h4 : d = 4 * 2 ^ (i - 2) := by
        rw [hi, pow_eq_mul 2 2 hi2]; norm_num
      rcases Nat.lt_or_ge j 2 with hj2 | hj2
      · interval_cases j
        · simp at hj
        · simp at hj
          have : 0 < 2 ^ (i - 2) := by positivity
          omega
      · have : d + 2 = 4 * 2 ^ (j - 2) := by
          rw [hj, pow_eq_mul 2 2 hj2]; norm_num
        omega
  · -- h odd: 2^c ≡ 2 (mod 8) forces c = 1, then h = 1
    have hc1 : c = 1 := by
      rcases Nat.lt_or_ge c 3 with hc3 | hc3
      · interval_cases c
        · rfl
        · simp at e; omega
      · have h8 : 2 ^ c = 8 * 2 ^ (c - 3) := by
          rw [pow_eq_mul 2 3 hc3]; norm_num
        omega
    subst hc1
    left
    exact ⟨three_pow_eq_three (by simpa using e), rfl⟩

/-! ## The terminal equation `3^h 2^A + 4 = 2^p (1 + 2^b)` -/

theorem key_equation {h A b p : ℕ} (hh : 1 ≤ h) (hA : 1 ≤ A) (hb : 1 ≤ b) (hp : p ≠ 2)
    (e : 2 ^ p * (2 ^ b + 1) = 3 ^ h * 2 ^ A + 4) :
    (h = 1 ∧ A = 1 ∧ b = 2 ∧ p = 1) ∨ (h = 2 ∧ A = 2 ∧ b = 2 ∧ p = 3) := by
  have hB : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [pow_eq_mul 2 1 hb]; norm_num
  have hA1 : 3 ^ h * 2 ^ A = 2 * (3 ^ h * 2 ^ (A - 1)) := by
    rw [pow_eq_mul 2 1 hA]; ring
  have h8 := three_pow_mod8 h
  rcases Nat.lt_or_ge p 3 with hp3 | hp3
  · interval_cases p
    · -- p = 0: parity
      simp at e; omega
    · -- p = 1
      rcases Nat.lt_or_ge A 2 with hA2 | hA2
      · have hA' : A = 1 := by omega
        subst hA'
        simp at e
        have g := gersonides_plus hh (show 3 ^ h + 1 = 2 ^ b by omega)
        left; exact ⟨g.1, rfl, g.2, rfl⟩
      · have : 3 ^ h * 2 ^ A = 4 * (3 ^ h * 2 ^ (A - 2)) := by
          rw [pow_eq_mul 2 2 hA2]; ring
        simp at e; omega
    · exact absurd rfl hp
  · -- p ≥ 3: write 2^p = 8 * 2^q
    have hP : 2 ^ p = 8 * 2 ^ (p - 3) := by rw [pow_eq_mul 2 3 hp3]; norm_num
    rw [hP] at e
    rcases Nat.lt_or_ge A 3 with hA3 | hA3
    · interval_cases A
      · -- A = 1: right side is 2 or 6 mod 8
        have : 8 * 2 ^ (p - 3) * (2 ^ b + 1) = 8 * (2 ^ (p - 3) * (2 ^ b + 1)) := by ring
        norm_num at e
        rcases h8 with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
      · -- A = 2: 2^(q+1) (2^b + 1) = 3^h + 1
        have e2 : 2 * 2 ^ (p - 3) * (2 ^ b + 1) = 3 ^ h + 1 := by
          have : 8 * 2 ^ (p - 3) * (2 ^ b + 1) = 4 * (2 * 2 ^ (p - 3) * (2 ^ b + 1)) := by ring
          norm_num at e; omega
        rcases Nat.lt_or_ge (p - 3) 2 with hq | hq
        · have hq' : p = 3 ∨ p = 4 := by omega
          rcases hq' with rfl | rfl
          · -- p = 3: 3^h = 2^(b+1) + 1
            simp at e2
            have g := gersonides_minus (h := h) (c := b + 1) (by omega)
              (by rw [show (2:ℕ) ^ (b + 1) = 2 * 2 ^ b by ring]; omega)
            rcases g with ⟨_, hc⟩ | ⟨h2, hc⟩
            · omega
            · right; exact ⟨h2, rfl, by omega, rfl⟩
          · -- p = 4: 4 (2^b + 1) = 3^h + 1, impossible mod 3
            simp at e2
            have h3h : 3 ^ h = 3 * 3 ^ (h - 1) := by rw [pow_eq_mul 3 1 hh]; norm_num
            rcases two_pow_mod3 b with t | t <;> omega
        · -- p ≥ 5: left side ≡ 0 (mod 8), right side ≡ 2 or 4 (mod 8)
          have hq4 : 2 ^ (p - 3) = 4 * 2 ^ (p - 5) := by
            rw [pow_eq_mul 2 2 hq, show p - 3 - 2 = p - 5 by omega]; norm_num
          have : 2 * 2 ^ (p - 3) * (2 ^ b + 1) = 8 * (2 ^ (p - 5) * (2 ^ b + 1)) := by
            rw [hq4]; ring
          rcases h8 with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
    · -- A ≥ 3: right side ≡ 4 (mod 8)
      have : 3 ^ h * 2 ^ A = 8 * (3 ^ h * 2 ^ (A - 3)) := by
        rw [pow_eq_mul 2 3 hA3]; ring
      have : 8 * 2 ^ (p - 3) * (2 ^ b + 1) = 8 * (2 ^ (p - 3) * (2 ^ b + 1)) := by ring
      omega

/-! ## Main theorem -/

/-- A segment `x 0, …, x n` of odd positive integers with `2^(p i) * x (i+1) = 3 * x i + 1`.
Oddness of every state makes `p i` the exact 2-adic valuation of `3 * x i + 1`.
`exc` says that at most one index has valuation different from 2. -/
theorem ts40 (x p : ℕ → ℕ) (n a b : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hx0 : x 0 = 2 ^ a + 1) (hxn : x n = 2 ^ b + 1)
    (step : ∀ i < n, 2 ^ (p i) * x (i + 1) = 3 * x i + 1)
    (odd : ∀ i ≤ n, x i % 2 = 1)
    (exc : ∀ i < n, ∀ j < n, p i ≠ 2 → p j ≠ 2 → i = j) :
    (n = 1 ∧ a = 1 ∧ b = 2) ∨ (n = 2 ∧ a = 4 ∧ b = 2) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  -- the last valuation is exceptional
  have plast : p r ≠ 2 := by
    intro h2
    have s := step r (by omega)
    rw [h2, hxn] at s
    rcases two_pow_mod3 b with t | t <;> omega
  -- all earlier valuations equal 2
  have p2 : ∀ i < r, p i = 2 := by
    intro i hi
    by_contra hne
    have := exc i (by omega) r (by omega) hne plast
    omega
  -- matching run: 4^t (x t - 1) = 3^t 2^a
  have run : ∀ t, t ≤ r → 4 ^ t * (x t - 1) = 3 ^ t * 2 ^ a := by
    intro t
    induction t with
    | zero => intro _; simp [hx0]
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have hs := step t (by omega)
      rw [p2 t (by omega)] at hs
      have ox := odd t (by omega)
      have ox' := odd (t + 1) (by omega)
      have lin : 4 * (x (t + 1) - 1) = 3 * (x t - 1) := by norm_num at hs; omega
      calc 4 ^ (t + 1) * (x (t + 1) - 1) = 4 ^ t * (4 * (x (t + 1) - 1)) := by ring
        _ = 4 ^ t * (3 * (x t - 1)) := by rw [lin]
        _ = 3 * (4 ^ t * (x t - 1)) := by ring
        _ = 3 ^ (t + 1) * 2 ^ a := by rw [h1]; ring
  have hr := run r le_rfl
  have oxr := odd r (by omega)
  obtain ⟨w, hw⟩ : ∃ w, x r - 1 = 2 * w := ⟨(x r - 1) / 2, by omega⟩
  have h4 : (4 : ℕ) ^ r = 2 ^ (2 * r) := by rw [pow_mul]; norm_num
  -- 2r < a
  have hlt : 2 * r < a := by
    by_contra hc
    push Not at hc
    have hsplit : (2 : ℕ) ^ (2 * r) = 2 ^ a * 2 ^ (2 * r - a) := pow_eq_mul 2 a hc
    rw [h4, hsplit, hw] at hr
    have hpos : 0 < (2 : ℕ) ^ a := by positivity
    have hc2 : 2 * (2 ^ (2 * r - a) * w) = 3 ^ r := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      calc 2 ^ a * (2 * (2 ^ (2 * r - a) * w)) = 2 ^ a * 2 ^ (2 * r - a) * (2 * w) := by ring
        _ = 3 ^ r * 2 ^ a := hr
        _ = 2 ^ a * 3 ^ r := by ring
    have hodd : 3 ^ r % 2 = 1 := by rw [Nat.pow_mod]; simp
    omega
  -- x r - 1 = 3^r 2^A with A = a - 2r ≥ 1
  set A := a - 2 * r with hAdef
  have hA : 1 ≤ A := by omega
  have hzr : x r - 1 = 3 ^ r * 2 ^ A := by
    have hsplit : (2 : ℕ) ^ a = 2 ^ (2 * r) * 2 ^ A := pow_eq_mul 2 (2 * r) (by omega)
    rw [h4, hsplit] at hr
    have hpos : 0 < (2 : ℕ) ^ (2 * r) := by positivity
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [hr]; ring
  -- terminal equation
  have last := step r (by omega)
  rw [hxn] at last
  have hxr : x r = 3 ^ r * 2 ^ A + 1 := by omega
  rw [hxr] at last
  have keq : 2 ^ (p r) * (2 ^ b + 1) = 3 ^ (r + 1) * 2 ^ A + 4 := by
    rw [last, pow_succ]; ring
  rcases key_equation (by omega) hA hb plast keq with ⟨h1, hA1, hb2, -⟩ | ⟨h2, hA2, hb2, -⟩
  · left; refine ⟨by omega, by omega, hb2⟩
  · right; refine ⟨by omega, by omega, hb2⟩

/-! ## The two segments exist -/

example : 2 ^ 1 * 5 = 3 * 3 + 1 ∧ 5 % 2 = 1 := by norm_num
example : 2 ^ 2 * 13 = 3 * 17 + 1 ∧ 2 ^ 3 * 5 = 3 * 13 + 1 ∧ 13 % 2 = 1 := by norm_num

#print axioms ts40

/-! ## The centre −1, written for y = −x > 0

For negative odd x put y = −x. Then x' = (3x + 1)/2^p becomes 2^p y' = 3y − 1, the fixed point is
y = 1 (x = −1) with valuation 1, and the analogue of `ts40` counts steps with valuation ≠ 1. -/

theorem neg_key {h A b p : ℕ} (hh : 1 ≤ h) (hA : 1 ≤ A) (hb : 1 ≤ b) (hp : p ≠ 1)
    (e : 2 ^ p * (2 ^ b + 1) = 3 ^ h * 2 ^ A + 2) : h = 2 ∧ A = 1 ∧ b = 2 ∧ p = 2 := by
  have hB : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [pow_eq_mul 2 1 hb]; norm_num
  have hA1 : 3 ^ h * 2 ^ A = 2 * (3 ^ h * 2 ^ (A - 1)) := by
    rw [pow_eq_mul 2 1 hA]; ring
  have h8 := three_pow_mod8 h
  rcases Nat.lt_or_ge p 2 with hp2 | hp2
  · -- p = 0: parity
    have hp0 : p = 0 := by omega
    subst hp0
    simp at e
    omega
  · have hP : 2 ^ p = 4 * 2 ^ (p - 2) := by rw [pow_eq_mul 2 2 hp2]; norm_num
    rw [hP] at e
    rcases Nat.lt_or_ge A 2 with hA2 | hA2
    · have hA' : A = 1 := by omega
      subst hA'
      have e2 : 2 * 2 ^ (p - 2) * (2 ^ b + 1) = 3 ^ h + 1 := by
        have : 4 * 2 ^ (p - 2) * (2 ^ b + 1) = 2 * (2 * 2 ^ (p - 2) * (2 ^ b + 1)) := by ring
        norm_num at e
        omega
      rcases Nat.lt_or_ge (p - 2) 2 with hq | hq
      · have hq' : p = 2 ∨ p = 3 := by omega
        rcases hq' with rfl | rfl
        · -- p = 2: 3^h = 2^(b+1) + 1
          simp at e2
          have g := gersonides_minus (h := h) (c := b + 1) (by omega)
            (by rw [show (2:ℕ) ^ (b + 1) = 2 * 2 ^ b by ring]; omega)
          rcases g with ⟨_, hc⟩ | ⟨h2, hc⟩
          · omega
          · exact ⟨h2, rfl, by omega, rfl⟩
        · -- p = 3: impossible mod 3
          simp at e2
          have h3h : 3 ^ h = 3 * 3 ^ (h - 1) := by rw [pow_eq_mul 3 1 hh]; norm_num
          rcases two_pow_mod3 b with t | t <;> omega
      · -- p ≥ 4: left side ≡ 0 (mod 8), right side ≡ 2 or 4 (mod 8)
        have hq4 : 2 ^ (p - 2) = 4 * 2 ^ (p - 4) := by
          rw [pow_eq_mul 2 2 hq, show p - 2 - 2 = p - 4 by omega]; norm_num
        have : 2 * 2 ^ (p - 2) * (2 ^ b + 1) = 8 * (2 ^ (p - 4) * (2 ^ b + 1)) := by
          rw [hq4]; ring
        rcases h8 with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
    · -- A ≥ 2: right side ≡ 2 (mod 4)
      have : 3 ^ h * 2 ^ A = 4 * (3 ^ h * 2 ^ (A - 2)) := by
        rw [pow_eq_mul 2 2 hA2]; ring
      have : 4 * 2 ^ (p - 2) * (2 ^ b + 1) = 4 * (2 ^ (p - 2) * (2 ^ b + 1)) := by ring
      omega

/-- Segments of `y ↦ (3y − 1)/2^p` (that is, of the Syracuse map on x = −y) from `2^a + 1` to
`2^b + 1` with at most one valuation different from 1: only `5 → 7 → 5`, i.e. `−5 → −7 → −5`. -/
theorem neg_centre (y p : ℕ → ℕ) (n a b : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hy0 : y 0 = 2 ^ a + 1) (hyn : y n = 2 ^ b + 1)
    (step : ∀ i < n, 2 ^ (p i) * y (i + 1) + 1 = 3 * y i)
    (odd : ∀ i ≤ n, y i % 2 = 1)
    (exc : ∀ i < n, ∀ j < n, p i ≠ 1 → p j ≠ 1 → i = j) :
    n = 2 ∧ a = 2 ∧ b = 2 := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  have plast : p r ≠ 1 := by
    intro h1
    have s := step r (by omega)
    rw [h1, hyn] at s
    norm_num at s
    rcases two_pow_mod3 b with t | t <;> omega
  have p1 : ∀ i < r, p i = 1 := by
    intro i hi
    by_contra hne
    have := exc i (by omega) r (by omega) hne plast
    omega
  have run : ∀ t, t ≤ r → 2 ^ t * (y t - 1) = 3 ^ t * 2 ^ a := by
    intro t
    induction t with
    | zero => intro _; simp [hy0]
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have hs := step t (by omega)
      rw [p1 t (by omega)] at hs
      have oy := odd t (by omega)
      have oy' := odd (t + 1) (by omega)
      have lin : 2 * (y (t + 1) - 1) = 3 * (y t - 1) := by norm_num at hs; omega
      calc 2 ^ (t + 1) * (y (t + 1) - 1) = 2 ^ t * (2 * (y (t + 1) - 1)) := by ring
        _ = 2 ^ t * (3 * (y t - 1)) := by rw [lin]
        _ = 3 * (2 ^ t * (y t - 1)) := by ring
        _ = 3 ^ (t + 1) * 2 ^ a := by rw [h1]; ring
  have hr := run r le_rfl
  have oyr := odd r (by omega)
  obtain ⟨w, hw⟩ : ∃ w, y r - 1 = 2 * w := ⟨(y r - 1) / 2, by omega⟩
  have hlt : r < a := by
    by_contra hc
    push Not at hc
    have hsplit : (2 : ℕ) ^ r = 2 ^ a * 2 ^ (r - a) := pow_eq_mul 2 a hc
    rw [hsplit, hw] at hr
    have hpos : 0 < (2 : ℕ) ^ a := by positivity
    have hc2 : 2 * (2 ^ (r - a) * w) = 3 ^ r := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      calc 2 ^ a * (2 * (2 ^ (r - a) * w)) = 2 ^ a * 2 ^ (r - a) * (2 * w) := by ring
        _ = 3 ^ r * 2 ^ a := hr
        _ = 2 ^ a * 3 ^ r := by ring
    have hodd : 3 ^ r % 2 = 1 := by rw [Nat.pow_mod]; simp
    omega
  set A := a - r with hAdef
  have hA : 1 ≤ A := by omega
  have hzr : y r - 1 = 3 ^ r * 2 ^ A := by
    have hsplit : (2 : ℕ) ^ a = 2 ^ r * 2 ^ A := pow_eq_mul 2 r (by omega)
    rw [hsplit] at hr
    have hpos : 0 < (2 : ℕ) ^ r := by positivity
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [hr]; ring
  have last := step r (by omega)
  rw [hyn] at last
  have hyr : y r = 3 ^ r * 2 ^ A + 1 := by omega
  rw [hyr] at last
  have h3 : 3 * (3 ^ r * 2 ^ A + 1) = 3 ^ (r + 1) * 2 ^ A + 3 := by ring
  have keq : 2 ^ (p r) * (2 ^ b + 1) = 3 ^ (r + 1) * 2 ^ A + 2 := by omega
  obtain ⟨h2, hA1, hb2, -⟩ := neg_key (by omega) hA hb plast keq
  exact ⟨by omega, by omega, hb2⟩

example : 2 ^ 1 * 7 + 1 = 3 * 5 ∧ 2 ^ 2 * 5 + 1 = 3 * 7 := by norm_num

#print axioms neg_centre

end MATEX.TS40
