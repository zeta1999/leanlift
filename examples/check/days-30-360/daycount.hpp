#pragma once

namespace accrual {

inline bool is_leap(int y) { return y % 4 == 0 && (y % 100 != 0 || y % 400 == 0); }

inline bool last_of_february(int y, int m, int d) { return m == 2 && d == (is_leap(y) ? 29 : 28); }

// Days between two dates (YYYYMMDD, start <= end) by the 30/360 US (bond basis) rule:
// 1. If both dates are the last day of February, the end day becomes 30.
// 2. If the start date is the last day of February, the start day becomes 30.
// 3. If the end day is 31 and the start day is 30 or 31, the end day becomes 30.
// 4. If the start day is 31, it becomes 30.
// 5. Days = 360 * (y2 - y1) + 30 * (m2 - m1) + (d2 - d1).
inline int days_30_360(int start, int end) {
    int y1 = start / 10000, m1 = start / 100 % 100, d1 = start % 100;
    int y2 = end / 10000, m2 = end / 100 % 100, d2 = end % 100;
    if (last_of_february(y1, m1, d1)) {
        if (last_of_february(y2, m2, d2)) d2 = 30;
        d1 = 30;
    }
    if (d1 == 31) d1 = 30;
    if (d2 == 31 && d1 >= 30) d2 = 30;
    return 360 * (y2 - y1) + 30 * (m2 - m1) + (d2 - d1);
}

} // namespace accrual
