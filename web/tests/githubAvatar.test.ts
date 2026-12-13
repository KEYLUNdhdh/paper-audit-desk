import { describe, expect, it } from 'vitest'
import { avatarKey, avatarUrl, githubLogin } from '../src/lib/githubAvatar'

describe('GitHub avatars', () => {
  it('shares one thumbnail and backup across casing, mentions and display sizes', () => {
    const login = githubLogin('  @User-7 ')
    expect(login).toBe('user-7')
    expect(avatarUrl(login)).toBe('https://avatars.githubusercontent.com/user-7?s=128')
    expect(avatarKey(login)).toBe(avatarKey(githubLogin('USER-7')))
  })

  it('skips placeholders, malformed logins and non-account strings', () => {
    for (const value of [undefined, '', '@', 'unknown', 'a b', '-user', 'a--b', 'a/', 'a?b', 'https://github.com/a', 'a'.repeat(40)]) {
      expect(githubLogin(value)).toBe('')
    }
    expect(githubLogin('a'.repeat(39))).toHaveLength(39)
  })
})
