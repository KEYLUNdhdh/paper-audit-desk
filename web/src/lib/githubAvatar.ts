// Shared by the browser and the standalone export. Only accept a single
// public login, never a URL, a paper ID, or a missing-claim placeholder.
export function githubLogin(user?: string): string {
  const login = user?.trim().replace(/^@/, '').toLowerCase() ?? ''
  return login !== 'unknown' && login.length <= 39 && /^[a-z0-9]+(?:-[a-z0-9]+)*$/.test(login)
    ? login : ''
}

// One size for every placement, including the 64px profile at 2x density.
export const avatarUrl = (login: string) => `https://avatars.githubusercontent.com/${login}?s=128`
export const avatarKey = (login: string) => `avatars/${login}`
